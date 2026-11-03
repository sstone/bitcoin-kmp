/*
 * Copyright 2026 ACINQ SAS
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */
package fr.acinq.bitcoin.psbt

import fr.acinq.bitcoin.*
import fr.acinq.bitcoin.BtcSerializer.Companion.uint64
import fr.acinq.bitcoin.Crypto.isPubKeyValid
import fr.acinq.bitcoin.LexicographicalOrdering.isLessThan
import fr.acinq.bitcoin.Satoshi.Companion.sumInRange
import fr.acinq.bitcoin.SigHash.SIGHASH_ALL
import fr.acinq.bitcoin.SigHash.SIGHASH_DEFAULT
import fr.acinq.bitcoin.crypto.Pack
import fr.acinq.bitcoin.io.ByteArrayInput
import fr.acinq.bitcoin.io.ByteArrayOutput
import fr.acinq.bitcoin.io.readNBytes
import fr.acinq.bitcoin.psbt.Psbt
import fr.acinq.bitcoin.utils.Either
import fr.acinq.bitcoin.utils.flatMap
import fr.acinq.bitcoin.utils.getOrElse
import kotlin.Int
import kotlin.collections.plus
import kotlin.experimental.and
import kotlin.experimental.or
import kotlin.jvm.JvmStatic
import fr.acinq.bitcoin.io.Input as IoInput
import fr.acinq.bitcoin.io.Output as IoOutput

/**
 * Partially Signed Bitcoin Transaction, with support for PSBT v2
 */
@ConsistentCopyVisibility
public data class Psbt internal constructor(
    val xpub: Map<ExtendedPublicKeyWithMaster, PublicKeyOrigin> = mapOf(),
    val txVersion: Long? = null,
    val fallbackLockTime: Long? = null,
    val txModifiable: Byte? = null,
    val version: Int? = null,
    val proprietary: Set<Generic> = setOf(),
    val unknown: Set<Generic> = setOf(),
    val inputs: List<Input> = listOf(),
    val outputs: List<Output> = listOf()
) {

    init {
        ensure(inputs.map { it.outPoint }.toSet().size == inputs.size) { PsbtError.ParseError("duplicate inputs") }
    }

    public fun getVersion(): Int = version ?: 0

    /**
     * @return the time lock for this PSBT's transaction, or null if inputs have conflicting time locks and a global time lock cannot be computed
     */
    public fun computeTimeLock(): Long? {
        if (getVersion() >= 2) {
            var timeLock: Long? = 0
            var heightLock: Long? = 0
            inputs.forEach {
                if (it.timeLocktime != null && it.heightLockTime == null) {
                    heightLock = null // Transaction can no longer have a height locktime
                    if (timeLock == null) return null
                } else if (it.timeLocktime == null && it.heightLockTime != null) {
                    timeLock = null // Transaction can no longer have a time locktime
                    if (heightLock == null) return null
                }
                if (it.timeLocktime != null && timeLock != null) {
                    timeLock = maxOf(timeLock, it.timeLocktime)
                }
                if (it.heightLockTime != null && heightLock != null) {
                    heightLock = maxOf(heightLock, it.heightLockTime)
                }
            }
            if (heightLock != null && heightLock > 0) return heightLock
            if (timeLock != null && timeLock > 0) return timeLock
        }
        return fallbackLockTime ?: 0
    }

    /**
     * @return the unsigned transaction for this PSBT, or null if time lock cannot be computed
     */
    public fun getUnsignedTx(): Transaction? = Transaction(
        version = txVersion ?: 0,
        txIn = inputs.map { it.toUnsignedTxIn() },
        txOut = outputs.map { it.txOut },
        lockTime = computeTimeLock() ?: return null
    )

    public fun getUniqueId(): ByteVector32? {
        var tx = getUnsignedTx() ?: return null
        if ((version ?: 0) >= 2) {
            tx = tx.copy(txIn = tx.txIn.map { it.copy(sequence = 0) })
        }
        return tx.txid.value
    }

    /**
     * @param other PSBT for the SAME transaction but with possible different information
     * @return a PSBT with merged inputs and outputs
     */
    public fun merge(other: Psbt): Either<PsbtError, Psbt> = psbtRun {
        ensure(getVersion() == other.getVersion()) { PsbtError.UpdateError("cannot add input or output with a different PSBT version") }
        ensure(getUniqueId() != null && getUniqueId() == other.getUniqueId()) { PsbtError.UpdateError("cannot merge psbt for a different transaction") }
        this.copy(
            txVersion = txVersion ?: other.txVersion,
            xpub = xpub + other.xpub.filterKeys { !xpub.contains(it) },
            fallbackLockTime = fallbackLockTime ?: other.fallbackLockTime,
            inputs = inputs.zip(other.inputs).map { it.first.merge(it.second) },
            outputs = outputs.zip(other.outputs).map { it.first.merge(it.second) },
            proprietary = proprietary + other.proprietary,
            unknown = unknown + other.unknown,
            txModifiable = if (txModifiable != null || other.txModifiable != null) {
                val ours = txModifiable ?: 0
                val theirs = other.txModifiable ?: 0
                (ours and theirs) or ((ours and 4) or (theirs and 4)) // SIGHASH_SINGLE Modifiable (bit 2) needs to be bitwise OR'd
            } else null
        )
    }

    /**
     * Add an input to this PSBT. This PSBT must be modifiable, the input version must match this PSBT's version, and the input's lock times, if any, must be compatible with
     * this PSBT's lock times if any.
     * @param input input to add
     * @return an updated PSBT
     */
    public fun addInput(input: Input): Either<PsbtError, Psbt> = psbtRun {
        ensure(getVersion() == input.psbtVersion) { PsbtError.UpdateError("cannot add input or output with a different PSBT version") }
        ensure(inputs.find { it.outPoint == input.outPoint } == null) { PsbtError.UpdateError("duplicate input") }

        if (getVersion() < 2) {
            return Either.Right(this.copy(inputs = inputs + input.copy(partialSignature = mapOf(), taprootKeySignature = null, taprootScriptSignature = mapOf(), finalScriptSig = null, finalScriptWitness = null)))
        }

        ensure(txModifiable != null && txModifiable.toInt() and 0x01 != 0) { PsbtError.UpdateError("modifiable bit not set") }

        if (input.timeLocktime != null || input.heightLockTime != null) {
            val oldTimeLock = computeTimeLock()
            ensure(oldTimeLock != null) { PsbtError.UpdateError("incompatible time lock") }
            var timeLockTime: Long? = input.timeLocktime
            var heightLockTime: Long? = input.heightLockTime
            var hasSignatures = false
            inputs.forEach {
                if (it.timeLocktime != null && it.heightLockTime == null) {
                    heightLockTime = null
                    ensure(timeLockTime != null) { PsbtError.UpdateError("incompatible time lock") }
                } else if (it.timeLocktime == null && it.heightLockTime != null) {
                    timeLockTime = null
                    ensure(heightLockTime != null) { PsbtError.UpdateError("incompatible time lock") }
                }
                if (it.timeLocktime != null && timeLockTime != null) {
                    timeLockTime = maxOf(timeLockTime, it.timeLocktime)
                }
                if (it.heightLockTime != null && heightLockTime != null) {
                    heightLockTime = maxOf(heightLockTime, it.heightLockTime)
                }
                if (it.hasSignatures()) {
                    hasSignatures = true
                }
            }
            var newTimeLock = fallbackLockTime ?: 0
            if (heightLockTime != null && heightLockTime > 0) {
                newTimeLock = heightLockTime
            } else if (timeLockTime != null && timeLockTime > 0) {
                newTimeLock = timeLockTime
            }
            if (hasSignatures) {
                ensure(newTimeLock == oldTimeLock) { PsbtError.UpdateError("incompatible time lock") }
            }
        }
        this.copy(inputs = inputs + input)
    }


    /**
     * @param output PSBT output. IT's version, if any, must match this PSBT's version.
     * @return an updated PSBT
     */
    public fun addOutput(output: Output): Either<PsbtError, Psbt> = psbtRun {
        ensure(getVersion() == output.psbtVersion) { PsbtError.UpdateError("incompatible psbt versions") }
        if (getVersion() < 2) {
            return Either.Right(this.copy(outputs = outputs + output))
        }
        ensure(txModifiable != null && txModifiable.toInt() and 0x02 != 0) { PsbtError.UpdateError("modifiable bit not set") }
        this.copy(outputs = outputs + output)
    }

    public fun updateInput(
        inputIndex: Int,
        witnessUtxo: TxOut? = null,
        nonWitnessUtxo: Transaction? = null,
        redeemScript: List<ScriptElt>? = null,
        witnessScript: List<ScriptElt>? = null,
        finalScriptSig: ByteVector? = null,
        finalScriptWitness: ScriptWitness? = null,
        ripemd160Preimages: Set<ByteVector> = setOf(),
        sha256Preimages: Set<ByteVector> = setOf(),
        hash160Preimages: Set<ByteVector> = setOf(),
        hash256Preimages: Set<ByteVector> = setOf(),
        sighashType: Int? = null,
        bip32Derivation: Map<PublicKey, PublicKeyOrigin> = mapOf(),
        taprootKeySignature: ByteVector? = null,
        taprootInternalKey: XonlyPublicKey? = null,
        taprootBip32Derivation: Map<XonlyPublicKey, XonlyPublicKeyOrigin> = mapOf()
    ): Either<PsbtError, Psbt> = psbtRun {
        ensure(inputIndex < inputs.size) { PsbtError.GenericError(IndexOutOfBoundsException()) }
        nonWitnessUtxo?.let { tx ->
            ensure(tx.txid == inputs[inputIndex].previousTxId) { PsbtError.UpdateError("non-witness UTXO does not match previous tx id or previous tx output index") }
            ensure(tx.txOut.size > inputs[inputIndex].previousOutputIndex) { PsbtError.UpdateError("non-witness UTXO does not match previous tx id or previous tx output index") }
            witnessUtxo?.let { ensure(it == tx.txOut[inputs[inputIndex].previousOutputIndex.toInt()]) { PsbtError.UpdateError("witness utxo does not match non-witness utxo") } }
            inputs[inputIndex].witnessUtxo?.let { ensure(it == tx.txOut[inputs[inputIndex].previousOutputIndex.toInt()]) { PsbtError.UpdateError("witness utxo does not match non-witness utxo") } }
        }
        witnessUtxo?.let { txOut ->
            inputs[inputIndex].nonWitnessUtxo?.let { ensure(it.txOut[inputs[inputIndex].previousOutputIndex.toInt()] == txOut) { PsbtError.UpdateError("witness utxo does not match non-witness utxo") } }
        }

        this.copy(
            inputs = this.inputs.updated(
                inputIndex,
                inputs[inputIndex].copy(
                    witnessUtxo = witnessUtxo ?: inputs[inputIndex].witnessUtxo,
                    nonWitnessUtxo = nonWitnessUtxo ?: inputs[inputIndex].nonWitnessUtxo,
                    redeemScript = redeemScript?.let { Script.write(it).byteVector() } ?: inputs[inputIndex].redeemScript,
                    witnessScript = witnessScript?.let { Script.write(it).byteVector() } ?: inputs[inputIndex].witnessScript,
                    finalScriptSig = finalScriptSig ?: inputs[inputIndex].finalScriptSig,
                    finalScriptWitness = finalScriptWitness ?: inputs[inputIndex].finalScriptWitness,
                    ripemd160Preimages = inputs[inputIndex].ripemd160Preimages + ripemd160Preimages,
                    sha256Preimages = inputs[inputIndex].sha256Preimages + sha256Preimages,
                    hash160Preimages = inputs[inputIndex].hash160Preimages + hash160Preimages,
                    hash256Preimages = inputs[inputIndex].hash256Preimages + hash256Preimages,
                    sigHashType = sighashType ?: inputs[inputIndex].sigHashType,
                    bip32Derivation = inputs[inputIndex].bip32Derivation + bip32Derivation,
                    taprootKeySignature = taprootKeySignature ?: inputs[inputIndex].taprootKeySignature,
                    taprootInternalKey = taprootInternalKey ?: inputs[inputIndex].taprootInternalKey,
                    taprootBip32Derivation = inputs[inputIndex].taprootBip32Derivation + taprootBip32Derivation,
                )))
    }

    public fun updateInput(
        outPoint: OutPoint,
        witnessUtxo: TxOut? = null,
        nonWitnessUtxo: Transaction? = null,
        redeemScript: List<ScriptElt>? = null,
        witnessScript: List<ScriptElt>? = null,
        finalScriptSig: ByteVector? = null,
        finalScriptWitness: ScriptWitness? = null,
        ripemd160Preimages: Set<ByteVector> = setOf(),
        sha256Preimages: Set<ByteVector> = setOf(),
        hash160Preimages: Set<ByteVector> = setOf(),
        hash256Preimages: Set<ByteVector> = setOf(),
        sighashType: Int? = null,
        derivationPaths: Map<PublicKey, PublicKeyOrigin> = mapOf(),
        taprootKeySignature: ByteVector? = null,
        taprootInternalKey: XonlyPublicKey? = null,
        taprootDerivationPaths: Map<XonlyPublicKey, XonlyPublicKeyOrigin> = mapOf()
    ): Either<PsbtError, Psbt> = psbtRun {
        inputs.indexOfFirst { it.outPoint == outPoint }.also { ensure(it >= 0) { PsbtError.UpdateError("cannot find input for $outPoint") } }
    }.flatMap {
        updateInput(
            it,
            witnessUtxo,
            nonWitnessUtxo,
            redeemScript,
            witnessScript,
            finalScriptSig,
            finalScriptWitness,
            ripemd160Preimages,
            sha256Preimages,
            hash160Preimages,
            hash256Preimages,
            sighashType,
            derivationPaths,
            taprootKeySignature,
            taprootInternalKey,
            taprootDerivationPaths
        )
    }

    /**
     * @param tx transaction spent by this PSBT
     * @return an updated PSBT where all inputs that spend the provided transaction have been updated (both witness utxo and non-witness utxo fields)
     */
    public fun updateNonWitnessUtxo(tx: Transaction): Either<PsbtError, Psbt> = psbtRun {
        var updated = this
        for (i in updated.inputs.indices) {
            val input = updated.inputs[i]
            if (input.previousTxId != tx.txid) continue
            ensure(input.previousOutputIndex < tx.txOut.size) { PsbtError.UpdateError("non-witness UTXO does not match previous tx id or previous tx output index") }
            input.witnessUtxo?.let { txOut -> ensure(txOut == tx.txOut[input.previousOutputIndex.toInt()]) { PsbtError.UpdateError("non-witness utxo does match spent outpoint but not the current witness utxo") } }
            updated = updated.copy(inputs = updated.inputs.updated(i, input.copy(nonWitnessUtxo = tx, witnessUtxo = tx.txOut[input.previousOutputIndex.toInt()])))
        }
        updated
    }

    public fun finalizeInputs(): Either<PsbtError, Psbt> = psbtRun {

        fun finalize(input: Input): Input {
            var result = input
            val txOut = result.getUtxo().getOrElse { throw PsbtException(it) }
            when {
                Script.isPay2pkh(txOut.publicKeyScript.toByteArray()) -> {
                    ensure(input.finalScriptSig != null) { PsbtError.MissingInputs("missing signature script") }
                }

                Script.isPay2sh(txOut.publicKeyScript.toByteArray()) -> {
                    ensure(input.redeemScript != null) { PsbtError.UpdateError("missing redeem script") }
                    ensure(txOut.publicKeyScript == Script.write(Script.pay2sh(input.redeemScript!!.toByteArray())).byteVector()) { PsbtError.UpdateError("pubkey script mismatch") }
                    when {
                        Script.isPay2wpkh(input.redeemScript.toByteArray()) -> {
                            val scriptSig = listOf(OP_PUSHDATA(input.redeemScript))
                            ensure(input.finalScriptWitness != null) { PsbtError.MissingInputs("missing script witness") }
                            result = result.copy(finalScriptSig = Script.write(scriptSig).byteVector())
                        }

                        Script.isPay2wsh(input.redeemScript.toByteArray()) -> {
                            ensure(input.witnessScript != null) { PsbtError.MissingInputs("missing witness script") }
                            ensure(input.redeemScript == Script.write(Script.pay2wsh(input.witnessScript!!.toByteArray())).byteVector()) { PsbtError.UpdateError("pubkey script mismatch") }
                            ensure(input.finalScriptWitness != null) { PsbtError.MissingInputs("missing script witness") }
                            val scriptSig = listOf(OP_PUSHDATA(input.redeemScript))
                            result = result.copy(finalScriptSig = Script.write(scriptSig).byteVector())
                        }

                        else -> {
                            ensure(result.finalScriptSig != null) { PsbtError.MissingInputs("missing signature script") }
                        }
                    }
                }

                Script.isPay2wpkh(txOut.publicKeyScript.toByteArray()) -> {
                    ensure(input.finalScriptWitness != null) { PsbtError.MissingInputs("missing final script witness") }
                }

                Script.isPay2wsh(txOut.publicKeyScript.toByteArray()) -> {
                    ensure(input.finalScriptWitness != null) { PsbtError.MissingInputs("missing final script witness") }
                    input.witnessScript?.let {
                        ensure(txOut.publicKeyScript == Script.write(Script.pay2wsh(input.witnessScript)).byteVector()) { PsbtError.UpdateError("pubkey script mismatch") }
                    }
                }

                Script.isPay2tr(txOut.publicKeyScript.toByteArray()) -> {
                    ensure(input.finalScriptWitness != null) { PsbtError.MissingInputs("missing final script witness") }
                }

                txOut.publicKeyScript == Script.write(Script.pay2anchor).byteVector() -> {
                    result = result.copy(finalScriptWitness = Script.witnessPay2anchor)
                }

                else -> throw PsbtException(PsbtError.SigningError("unsupported input type"))
            }
            return result.copy(redeemScript = null, witnessScript = null, partialSignature = mapOf(), bip32Derivation = mapOf(), taprootBip32Derivation = mapOf(), sigHashType = null)
        }

        this.copy(inputs = this.inputs.map { finalize(it) })
    }

    public fun getInput(i: Int): Either<PsbtError, Input> = psbtRun { inputs[i] }

    public fun getInput(outPoint: OutPoint): Either<PsbtError, Input> = psbtRun {
        val i = inputs.indexOfFirst { it.outPoint == outPoint }.also { ensure(it >= 0) { PsbtError.UpdateError("cannot find input for $outPoint") } }
        inputs[i]
    }

    public fun sign(outPoint: OutPoint, priv: PrivateKey): Either<PsbtError, Pair<Psbt, ByteArray>> = psbtRun {
        inputs.indexOfFirst { it.outPoint == outPoint }.also { ensure(it >= 0) { PsbtError.UpdateError("cannot find input for $outPoint") } }
    }.flatMap { sign(it, priv) }


    /**
     * Sign a PSBT input. Supports BIP84 and BIP86 inputs only. For other types of inputs you will have to generate signatures and script witness manually.
     *
     * @param i input index
     * @param priv private key
     * @return a PSBT with the corresponding input signed if the private key matches the input utxo, and the signature
     */
    public fun sign(i: Int, priv: PrivateKey, sighashType: Int? = null, doFinalize: Boolean = false): Either<PsbtError, Pair<Psbt, ByteArray>> = psbtRun {
        val input = inputs[i]
        if (sighashType != null && inputs[i].sigHashType != null) ensure(sighashType == inputs[i].sigHashType) { PsbtError.SigningError("input sighash does not match provided sighash") }
        val txOut = input.getUtxo().getOrElse { throw PsbtException(it) }
        val sigHash = sighashType ?: inputs[i].sigHashType ?: if (Script.isPay2tr(txOut.publicKeyScript.toByteArray())) SIGHASH_DEFAULT else SIGHASH_ALL
        val unsignedTx = getUnsignedTx() ?: throw PsbtException(PsbtError.MissingInputs("cannot compute unsigned tx"))
        if (SigHash.isHashSingle(sigHash)) {
            ensure(i < unsignedTx.txOut.size) { PsbtError.SigningError("SIGHASH_SINGLE with not enough outputs") }
        }

        fun finalizeInput(i: Input) = if (!doFinalize) i else i.copy(redeemScript = null, witnessScript = null, partialSignature = mapOf(), bip32Derivation = mapOf(), taprootBip32Derivation = mapOf(), sigHashType = null)

        val (signedInput, sig) = when {
            Script.isPay2pkh(txOut.publicKeyScript.toByteArray()) -> {
                ensure(input.nonWitnessUtxo != null) { PsbtError.MissingInputs("missing non-witness utxo") }
                val pub = priv.publicKey()
                ensure(txOut.publicKeyScript == Script.write(Script.pay2pkh(pub)).byteVector()) { PsbtError.UpdateError("pubkey script mismatch for input $i") }
                val sig = unsignedTx.signInput(i, txOut.publicKeyScript, sigHash, priv)
                val sigScript = listOf(OP_PUSHDATA(sig), OP_PUSHDATA(pub))
                input.copy(finalScriptSig = Script.write(sigScript).byteVector()) to sig
            }

            Script.isPay2sh(txOut.publicKeyScript.toByteArray()) -> {
                ensure(input.redeemScript != null) { PsbtError.UpdateError("pubkey script mismatch for input $i") }
                ensure(txOut.publicKeyScript == Script.write(Script.pay2sh(input.redeemScript!!.toByteArray())).byteVector()) { PsbtError.UpdateError("pubkey script mismatch for input $i") }
                val pub = priv.publicKey()
                when {
                    Script.isPay2wpkh(input.redeemScript.toByteArray()) -> {
                        val sig = unsignedTx.signInput(i, Script.pay2pkh(pub), sigHash, txOut.amount, SigVersion.SIGVERSION_WITNESS_V0, priv)
                        val witness = Script.witnessPay2wpkh(pub, sig.byteVector())
                        val scriptSig = listOf(OP_PUSHDATA(input.redeemScript))
                        input.copy(finalScriptWitness = witness, finalScriptSig = Script.write(scriptSig).byteVector()) to sig
                    }

                    Script.isPay2wsh(input.redeemScript.toByteArray()) -> {
                        ensure(input.witnessScript != null) { PsbtError.MissingInputs("missing witness script") }
                        ensure(input.redeemScript == Script.write(Script.pay2wsh(input.witnessScript!!.toByteArray())).byteVector()) { PsbtError.UpdateError("pubkey script mismatch for input $i") }
                        val sig = unsignedTx.signInput(i, input.witnessScript, sigHash, txOut.amount, SigVersion.SIGVERSION_WITNESS_V0, priv)
                        val scriptSig = listOf(OP_PUSHDATA(input.redeemScript))
                        input.copy(partialSignature = input.partialSignature + (pub to sig.byteVector()), finalScriptSig = Script.write(scriptSig).byteVector()) to sig
                    }

                    else -> {
                        ensure(input.nonWitnessUtxo != null) { PsbtError.MissingInputs("missing non-witness utxo") }
                        val sig = unsignedTx.signInput(i, input.redeemScript, sigHash, priv)
                        input.copy(partialSignature = input.partialSignature + (pub to sig.byteVector())) to sig
                    }
                }
            }

            Script.isPay2wpkh(txOut.publicKeyScript.toByteArray()) -> {
                val pub = priv.publicKey()
                ensure(txOut.publicKeyScript == Script.write(Script.pay2wpkh(pub)).byteVector()) { PsbtError.UpdateError("pubkey script mismatch for input $i") }
                val sig = unsignedTx.signInput(i, Script.pay2pkh(pub), sigHash, txOut.amount, SigVersion.SIGVERSION_WITNESS_V0, priv)
                val witness = Script.witnessPay2wpkh(pub, sig.byteVector())
                input.copy(finalScriptWitness = witness) to sig
            }

            Script.isPay2wsh(txOut.publicKeyScript.toByteArray()) && input.witnessScript != null -> {
                ensure(txOut.publicKeyScript == Script.write(Script.pay2wsh(input.witnessScript)).byteVector()) { PsbtError.UpdateError("pubkey script mismatch for input $i") }
                val sig = unsignedTx.signInput(i, input.witnessScript, sigHash, txOut.amount, SigVersion.SIGVERSION_WITNESS_V0, priv)
                val pub = priv.publicKey()
                input.copy(partialSignature = input.partialSignature + (pub to sig.byteVector())) to sig
            }

            Script.isPay2tr(txOut.publicKeyScript.toByteArray()) -> {
                val pub = priv.publicKey().xOnly()
                ensure(txOut.publicKeyScript == Script.write(Script.pay2tr(pub, Crypto.TaprootTweak.KeyPathTweak)).byteVector()) { PsbtError.UpdateError("pubkey script mismatch for input $i") }
                val spent = inputs.map { it.getUtxo().getOrElse { throw PsbtException(it) } }
                val sig = unsignedTx.signInputTaprootKeyPath(priv, i, spent, sigHash, null)
                val witness = Script.witnessKeyPathPay2tr(sig, sigHash)
                input.copy(finalScriptWitness = witness, taprootKeySignature = if (sigHash == SIGHASH_DEFAULT) sig else sig.concat(sigHash.toByte())) to sig.toByteArray()
            }

            txOut.publicKeyScript == Script.write(Script.pay2anchor).byteVector() -> {
                input.copy(finalScriptWitness = Script.witnessPay2anchor) to ByteArray(0)
            }

            else -> throw PsbtException(PsbtError.SigningError("unsupported input type"))
        }

        this.copy(inputs = inputs.updated(i, finalizeInput(signedInput))) to sig
    }

    public fun updateOutput(
        outputIndex: Int,
        redeemScript: ByteArray? = null,
        witnessScript: ByteArray? = null,
        bip32Derivation: Map<PublicKey, PublicKeyOrigin> = mapOf(),
        taprootInternalKey: XonlyPublicKey? = null,
        taprootTree: ScriptTree? = null,
        taprootBip32Derivation: Map<XonlyPublicKey, XonlyPublicKeyOrigin> = mapOf()
    ): Either<PsbtError, Psbt> = psbtRun {
        copy(
            outputs = outputs.updated(
                outputIndex, outputs[outputIndex].copy(
                    redeemScript = redeemScript?.byteVector() ?: outputs[outputIndex].redeemScript,
                    witnessScript = witnessScript?.byteVector() ?: outputs[outputIndex].witnessScript,
                    bip32Derivation = outputs[outputIndex].bip32Derivation + bip32Derivation,
                    taprootInternalKey = taprootInternalKey ?: outputs[outputIndex].taprootInternalKey,
                    taprootTree = taprootTree ?: outputs[outputIndex].taprootTree,
                    taprootBip32Derivation = outputs[outputIndex].taprootBip32Derivation + taprootBip32Derivation,
                )
            )
        )
    }

    /**
     * @return fees for this PSBT if UTXOs have been set for all inputs, or null
     */
    public fun computeFees(): Satoshi? {
        val spent = inputs.map { it.getUtxo().right?.amount ?: return null }.sumInRange() ?: return null
        val sent = outputs.map { it.amount }.sumInRange() ?: return null
        return spent - sent
    }

    /**
     * @return a signed transaction for this PSBT if all inputs are signed, the signed transaction is valid, and spends its inputs.
     */
    public fun extract(): Either<PsbtError, Transaction> = psbtRun {
        val signed = Transaction(
            version = txVersion ?: 0,
            txIn = inputs.map { it.toSignedTxIn() ?: throw PsbtException(PsbtError.ExtractError("some inputs are not signed")) },
            txOut = outputs.map { it.txOut },
            lockTime = computeTimeLock() ?: throw PsbtException(PsbtError.ExtractError("cannot compute time lock"))
        )
        ensure(!signed.isCoinbase()) { PsbtError.ExtractError("transaction cannot be a coinbase transaction") }
        signed.validate()
        val utxos = inputs.map { it.outPoint to it.getUtxo().getOrElse { throw PsbtException(it) } }.toMap()
        val spent = utxos.values.map { it.amount }.sumInRange() ?: throw PsbtException(PsbtError.ExtractError("input amounts out of range"))
        val sent = signed.txOut.map { it.amount }.sumInRange() ?: throw PsbtException(PsbtError.ExtractError("output amounts out of range"))
        ensure(spent >= sent) { PsbtError.ExtractError("negative fees") }
        signed.correctlySpends(utxos, ScriptFlags.STANDARD_SCRIPT_VERIFY_FLAGS)
        signed
    }

    public fun write(output: IoOutput) {
        Pack.writeInt32BE(0x70736274, output)
        output.write(0xff)

        // global map
        if (getVersion() < 2) {
            output.writeKeyValue(PSBT_GLOBAL_UNSIGNED_TX, byteArrayOf(), Transaction.write(getUnsignedTx()!!)) // unsigned tx is always computable for PSBT v0
        }
        xpub.entries.sortedWith { a, b -> LexicographicalOrdering.compare(a.key.extendedPublicKey.publicKey, b.key.extendedPublicKey.publicKey) }.forEach { entry ->
            val keyData = run {
                val buffer = ByteArrayOutput()
                Pack.writeInt32BE(entry.key.prefix.toInt(), buffer)
                entry.key.extendedPublicKey.write(buffer)
                buffer.toByteArray()
            }
            output.writeKeyValue(PSBT_GLOBAL_XPUB, keyData, entry.value.write())
        }
        if (getVersion() >= 2) {
            txVersion?.let { output.writeInt32(PSBT_GLOBAL_TX_VERSION, it.toInt()) }
            fallbackLockTime?.let { output.writeInt32(PSBT_GLOBAL_FALLBACK_LOCKTIME, it.toInt()) }
            output.writeCompact(PSBT_GLOBAL_INPUT_COUNT, inputs.size)
            output.writeCompact(PSBT_GLOBAL_OUTPUT_COUNT, outputs.size)
            txModifiable?.let { output.writeKeyValue(PSBT_GLOBAL_TX_MODIFIABLE, byteArrayOf(), byteArrayOf(it)) }
        }
        if (getVersion() > 0) {
            version?.let { output.writeInt32(PSBT_GLOBAL_VERSION, it) }
        }
        proprietary.forEach { output.writeGeneric(it) }
        unknown.forEach { output.writeGeneric(it) }
        BtcSerializer.writeVarint(0, output)

        inputs.forEach { it.write(output) }
        outputs.forEach { it.write(output) }
    }

    public fun write(): ByteArray {
        val bos = ByteArrayOutput()
        write(bos)
        return bos.toByteArray()
    }

    public companion object {
        /**
         * Build a PSBT v2 from a bitcoin transaction
         * @param tx bitcoin transaction
         */
        public fun build(tx: Transaction): Either<PsbtError, Psbt> = build(2, tx)

        /**
         * Build a PSBT from a bitcoin transaction.
         * @param version PSBT version. MUST BE null (unspecified, equivalent to 0), 0 or 2
         */
        public fun build(version: Int?, tx: Transaction): Either<PsbtError, Psbt> = psbtRun {
            Psbt(
                version = version.also { ensure(version == null || version == 0 || version == 2) { PsbtError.ParseError("invalid PSBT version $version") } },
                txVersion = tx.version,
                fallbackLockTime = tx.lockTime,
                inputs = tx.txIn.map {
                    Input(psbtVersion = version ?: 0, previousTxId = it.outPoint.txid, previousOutputIndex = it.outPoint.index, sequence = it.sequence)
                },
                outputs = tx.txOut.map {
                    Output(psbtVersion = version ?: 0, amount = it.amount, script = it.publicKeyScript)
                }
            )
        }

        private fun readInternal(ioInput: IoInput): Psbt {
            val magic = Pack.int32BE(ioInput)
            if (magic != 0x70736274) throw PsbtException(PsbtError.ParseError("invalid magic number"))
            val check = ioInput.read()
            if (check != 0xff) throw PsbtException(PsbtError.ParseError("invalid magic number"))
            var unsignedTx: Transaction? = null
            var inputCount = 0
            var outputCount = 0

            fun readGlobalMap(): Psbt {
                val xpub = mutableMapOf<ExtendedPublicKeyWithMaster, PublicKeyOrigin>()
                var txVersion: Long? = null
                var fallbackLockTime: Long? = null
                var txModifiable: Byte? = null
                var version: Int? = null
                val proprietary = mutableSetOf<Generic>()
                val unknown = mutableSetOf<Generic>()
                var foundTxVersion = false
                var foundFallbackLockTime = false
                var foundInputCount = false
                var foundOutputCount = false
                val currentKeys = mutableSetOf<ByteVector>()
                val mapType = PsbtError.MapType.GLOBAL

                while (ioInput.availableBytes > 0) {
                    val keyLength = ioInput.readCompact()
                    if (keyLength == 0) {
                        when (version ?: 0) {
                            0 -> {
                                ensure(unsignedTx != null) { PsbtError.ParseError("missing key", mapType, PSBT_GLOBAL_UNSIGNED_TX) }
                                ensure(!foundTxVersion) { PsbtError.ParseError("PSBT_GLOBAL_TX_VERSION is not allowed in PSBTv0", mapType, PSBT_GLOBAL_TX_VERSION) }
                                ensure(!foundFallbackLockTime) { PsbtError.ParseError("PSBT_GLOBAL_FALLBACK_LOCKTIME is not allowed in PSBTv0", mapType, PSBT_GLOBAL_FALLBACK_LOCKTIME) }
                                ensure(!foundInputCount) { PsbtError.ParseError("PSBT_GLOBAL_INPUT_COUNT is not allowed in PSBTv0", mapType, PSBT_GLOBAL_INPUT_COUNT) }
                                ensure(!foundOutputCount) { PsbtError.ParseError("PSBT_GLOBAL_OUTPUT_COUNT is not allowed in PSBTv0", mapType, PSBT_GLOBAL_OUTPUT_COUNT) }
                                ensure(txModifiable == null) { PsbtError.ParseError("PSBT_GLOBAL_TX_MODIFIABLE is not allowed in PSBTv0", mapType, PSBT_GLOBAL_TX_MODIFIABLE) }
                            }

                            1 -> throw PsbtException(PsbtError.ParseError("invalid psbt version 1", mapType, PSBT_GLOBAL_UNSIGNED_TX))
                            2 -> {
                                ensure(foundTxVersion) { PsbtError.ParseError("missing key", mapType, PSBT_GLOBAL_TX_VERSION) }
                                ensure((txVersion ?: 0) >= 2) { PsbtError.ParseError("invalid key", mapType, PSBT_GLOBAL_TX_VERSION) }
                                ensure(foundInputCount) { PsbtError.ParseError("missing key", mapType, PSBT_GLOBAL_INPUT_COUNT) }
                                ensure(foundOutputCount) { PsbtError.ParseError("missing key", mapType, PSBT_GLOBAL_OUTPUT_COUNT) }
                                ensure(unsignedTx == null) { PsbtError.ParseError("PSBT_GLOBAL_UNSIGNED_TX is not allowed in PSBTv2", mapType, PSBT_GLOBAL_UNSIGNED_TX) }
                            }

                            else -> throw PsbtException(PsbtError.ParseError("invalid psbt version $version", mapType, PSBT_GLOBAL_UNSIGNED_TX))
                        }
                        return Psbt(xpub, txVersion, fallbackLockTime, txModifiable, version, proprietary, unknown, listOf(), listOf())
                    }
                    val typeAndDataBuffer = ioInput.readNBytes(keyLength)!!
                    val typeAndData = ByteArrayInput(typeAndDataBuffer)
                    val keyType = BtcSerializer.varint(typeAndData).toInt()
                    if (currentKeys.contains(typeAndDataBuffer.byteVector())) throw PsbtException(PsbtError.ParseError("duplicate key", mapType, keyType))
                    currentKeys.add(typeAndDataBuffer.byteVector())

                    when (keyType) {
                        PSBT_GLOBAL_UNSIGNED_TX -> {
                            ensure(typeAndData.availableBytes == 0) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                            val tx = Transaction.read(ioInput.readBlob(), Protocol.PROTOCOL_VERSION or Transaction.SERIALIZE_TRANSACTION_NO_WITNESS)
                            tx.txIn.forEach {
                                ensure(it.signatureScript.isEmpty() && it.witness.isNull()) { PsbtError.ParseError("Unsigned tx does not have empty scriptSigs and scriptWitnesses", mapType, keyType) }
                            }
                            unsignedTx = tx
                            inputCount = tx.txIn.size
                            outputCount = tx.txOut.size
                            txVersion = tx.version
                            fallbackLockTime = tx.lockTime
                        }

                        PSBT_GLOBAL_XPUB -> {
                            ensure(typeAndData.availableBytes == 78) { PsbtError.ParseError("expected 78 bytes for xpub", mapType, keyType) }
                            val prefix = Pack.int32BE(typeAndData).toLong() and 0xFFFFFFFF
                            val xpub1 = DeterministicWallet.ExtendedPublicKey.decode(typeAndData.readNBytes(74)!!)
                            val keyOrigin = PublicKeyOrigin.read(ioInput)
                            ensure(keyOrigin.path.length() == xpub1.depth) { PsbtError.ParseError("key path length does not match xpub depth", mapType, keyType) }
                            ensure(keyOrigin.path.lastChildNumber == xpub1.path.lastChildNumber) { PsbtError.ParseError("key path last child number does not match xpub", mapType, keyType) }
                            xpub[ExtendedPublicKeyWithMaster(prefix, keyOrigin.fingerprint, xpub1.copy(path = keyOrigin.path))] = keyOrigin
                        }

                        PSBT_GLOBAL_TX_VERSION -> {
                            ensure(typeAndData.availableBytes == 0) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                            foundTxVersion = true
                            txVersion = ioInput.readInt32().toLong()
                        }

                        PSBT_GLOBAL_FALLBACK_LOCKTIME -> {
                            ensure(typeAndData.availableBytes == 0) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                            foundFallbackLockTime = true
                            fallbackLockTime = ioInput.readInt32().toLong()
                        }

                        PSBT_GLOBAL_INPUT_COUNT -> {
                            ensure(typeAndData.availableBytes == 0) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                            foundInputCount = true
                            inputCount = BtcSerializer.varint(ioInput.readBlob()).toInt()
                        }

                        PSBT_GLOBAL_OUTPUT_COUNT -> {
                            ensure(typeAndData.availableBytes == 0) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                            foundOutputCount = true
                            outputCount = BtcSerializer.varint(ioInput.readBlob()).toInt()
                        }

                        PSBT_GLOBAL_TX_MODIFIABLE -> {
                            ensure(typeAndData.availableBytes == 0) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                            txModifiable = ioInput.readUint8().toByte()
                        }

                        PSBT_GLOBAL_VERSION -> {
                            ensure(typeAndData.availableBytes == 0) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                            version = ioInput.readInt32()
                            ensure(version <= 2) { PsbtError.ParseError("invalid key", mapType, keyType) }
                        }

                        PSBT_GLOBAL_PROPRIETARY -> {
                            proprietary.add(Generic(PSBT_GLOBAL_PROPRIETARY, typeAndData.readNBytes(typeAndData.availableBytes)!!.byteVector(), ioInput.readBlob().byteVector()))
                        }

                        else -> {
                            unknown.add(Generic(keyType, typeAndData.readNBytes(typeAndData.availableBytes)!!.byteVector(), ioInput.readBlob().byteVector()))
                        }
                    }
                }
                throw PsbtException(PsbtError.ParseError("missing separator"))
            }

            val psbt = readGlobalMap()

            val inputs = buildList {
                repeat(inputCount) { index ->
                    val template = if (psbt.getVersion() < 2) {
                        Input(psbt.getVersion(), previousTxId = unsignedTx!!.txIn[index].outPoint.txid, previousOutputIndex = unsignedTx.txIn[index].outPoint.index, sequence = unsignedTx.txIn[index].sequence)
                    } else {
                        Input(psbt.getVersion(), previousTxId = TxId(ByteVector32.Zeroes), previousOutputIndex = -1)
                    }
                    val input = Input.read(ioInput, template)
                    add(input)
                }
            }
            ensure(inputs.map { it.outPoint }.toSet().size == inputs.size) { PsbtError.ParseError("duplicate inputs") }
            val outputs = buildList {
                repeat(outputCount) { index ->
                    val template = if (psbt.getVersion() < 2) {
                        Output(psbtVersion = psbt.getVersion(), amount = unsignedTx!!.txOut[index].amount, script = unsignedTx.txOut[index].publicKeyScript)
                    } else {
                        Output(psbt.getVersion())
                    }
                    add(Output.read(ioInput, template))
                }
            }
            return psbt.copy(inputs = inputs, outputs = outputs)
        }

        @JvmStatic
        public fun read(input: IoInput): Either<PsbtError, Psbt> = psbtRun { readInternal(input) }

        @JvmStatic
        public fun read(input: ByteArray): Either<PsbtError, Psbt> = read(ByteArrayInput(input))

        @JvmStatic
        public fun read(input: ByteVector): Either<PsbtError, Psbt> = read(input.toByteArray())

        /**
         * @return a joined PSBT. All inputs must be PSBT v0. No input in any of the PSBTs can be in more than one of the PSBTs.
         * All signatures are removed as they most probably are no longer valid.
         */
        @JvmStatic
        public fun join(psbts: List<Psbt>): Either<PsbtError, Psbt> = psbtRun {
            psbts.forEach { ensure(it.getVersion() == 0) { PsbtError.ParseError("invalid psbt version ${it.getVersion()}") } }
            // use the highest tx version and lowest locktime
            var psbt = Psbt(version = 0, txVersion = psbts.maxOf { it.txVersion ?: 1 }, fallbackLockTime = psbts.minOf { it.fallbackLockTime ?: 0 })
            psbts.forEach {
                it.inputs.forEach { input -> psbt = psbt.addInput(input).getOrElse { e -> throw PsbtException(e) } }
                it.outputs.forEach { output -> psbt = psbt.addOutput(output).getOrElse { e -> throw PsbtException(e) } }
            }
            psbt.copy(
                xpub = psbts.map { it.xpub }.fold(mapOf()) { a, b -> a + b },
                proprietary = psbts.map { it.proprietary }.fold(setOf()) { a, b -> a + b },
                unknown = psbts.map { it.unknown }.fold(setOf()) { a, b -> a + b },
            )
        }

        @JvmStatic
        public fun join(vararg psbts: Psbt): Either<PsbtError, Psbt> = join(psbts.toList())
    }
}

/**
 * @param prefix extended public key version bytes.
 * @param masterKeyFingerprint fingerprint of the master key.
 * @param extendedPublicKey BIP32 extended public key.
 */
public data class ExtendedPublicKeyWithMaster(val prefix: Long, val masterKeyFingerprint: Long, val extendedPublicKey: DeterministicWallet.ExtendedPublicKey)

public data class PublicKeyOrigin(val fingerprint: Long, val path: KeyPath) {
    internal fun write(output: IoOutput) {
        Pack.writeInt32BE(fingerprint.toInt(), output)
        path.path.forEach { Pack.writeInt32LE(it.toInt(), output) }
    }

    internal fun write(): ByteArray {
        val bos = ByteArrayOutput()
        write(bos)
        return bos.toByteArray()
    }

    internal companion object {
        internal fun read(input: IoInput): PublicKeyOrigin {
            val blob = input.readBlob()
            require(blob.size >= 4 && blob.size % 4 == 0) { "invalid keypath size: ${blob.size}" }
            val fingerprint = Pack.int32BE(blob).toUInt().toLong()
            val derivationPath = KeyPath((0 until (blob.size / 4) - 1).map { i -> Pack.int32LE(blob, 4 * (i + 1)).toUInt().toLong() })
            return PublicKeyOrigin(fingerprint, derivationPath)
        }
    }
}

public data class XonlyPublicKeyOrigin(val hashes: List<ByteVector32>, val fingerprint: Long, val path: KeyPath) {
    internal fun write(output: IoOutput) {
        BtcSerializer.writeVarint(hashes.size, output)
        hashes.forEach { output.write(it) }
        Pack.writeInt32BE(fingerprint.toInt(), output)
        path.path.forEach { Pack.writeInt32LE(it.toInt(), output) }
    }

    internal fun write(): ByteArray {
        val bos = ByteArrayOutput()
        write(bos)
        return bos.toByteArray()
    }

    internal companion object {
        fun read(input: IoInput): XonlyPublicKeyOrigin {
            val blob = input.readBlob()
            val bis = ByteArrayInput(blob)
            val count = bis.readCompact()
            val hashes = buildList {
                repeat(count) {
                    add(bis.readNBytes(32)!!.byteVector32())
                }
            }
            require(bis.availableBytes >= 4 && bis.availableBytes % 4 == 0) { "invalid keypath size: ${bis.availableBytes}" }
            val fingerprint = Pack.int32BE(bis).toLong() and 0xFFFFFFFF

            val derivationPath = buildList {
                while (bis.availableBytes >= 4) {
                    add(Pack.int32LE(bis).toLong() and 0xFFFFFFFF)
                }
            }
            return XonlyPublicKeyOrigin(hashes, fingerprint, KeyPath(derivationPath))
        }
    }
}

public data class Generic(val keyType: Int, val keyData: ByteVector, val value: ByteVector)

/**
 * PSBT Input
 */
public data class Input(
    val psbtVersion: Int,
    val previousTxId: TxId,
    val previousOutputIndex: Long,
    val nonWitnessUtxo: Transaction? = null,
    val witnessUtxo: TxOut? = null,
    val partialSignature: Map<PublicKey, ByteVector> = mapOf(),
    val ripemd160Preimages: Set<ByteVector> = setOf(),
    val sha256Preimages: Set<ByteVector> = setOf(),
    val hash160Preimages: Set<ByteVector> = setOf(),
    val hash256Preimages: Set<ByteVector> = setOf(),
    val sigHashType: Int? = null,
    val redeemScript: ByteVector? = null,
    val witnessScript: ByteVector? = null,
    val bip32Derivation: Map<PublicKey, PublicKeyOrigin> = mapOf(),
    val finalScriptSig: ByteVector? = null,
    val finalScriptWitness: ScriptWitness? = null,
    val timeLocktime: Long? = null,
    val heightLockTime: Long? = null,
    val taprootKeySignature: ByteVector? = null,
    val taprootScriptSignature: Map<Pair<XonlyPublicKey, ByteVector32>, ByteVector> = mapOf(),
    val taprootLeafScript: Map<ByteVector, ByteVector> = mapOf(),
    val taprootBip32Derivation: Map<XonlyPublicKey, XonlyPublicKeyOrigin> = mapOf(),
    val taprootInternalKey: XonlyPublicKey? = null,
    val taprootMerkleRoot: ByteVector32? = null,
    val sequence: Long? = null,
    val proprietary: Set<Generic> = setOf(),
    val unknown: Set<Generic> = setOf(),
) {
    init {
        nonWitnessUtxo?.let {
            ensure(previousOutputIndex < it.txOut.size) { PsbtError.ParseError("non-witness utxo does not match outpoint") }
            ensure(previousTxId == it.txid) { PsbtError.ParseError("non-witness utxo does not match outpoint") }
            ensure(it.txOut[previousOutputIndex.toInt()].amount >= Satoshi(0) && it.txOut[previousOutputIndex.toInt()].amount <= Satoshi.MAX_MONEY) { PsbtError.ParseError("invalid non-witness utxo") }
            if (witnessUtxo != null) {
                ensure(witnessUtxo == it.txOut[previousOutputIndex.toInt()]) { PsbtError.ParseError("witness utxo and non-witness utxo mismatch") }
            }
        }
        if (witnessUtxo != null) {
            ensure(witnessUtxo.amount >= Satoshi(0) && witnessUtxo.amount <= Satoshi.MAX_MONEY) { PsbtError.ParseError("invalid non-witness utxo") }
        }
    }

    public val outPoint: OutPoint = OutPoint(previousTxId, previousOutputIndex)

    public fun toUnsignedTxIn(): TxIn = TxIn(outPoint, sequence = sequence ?: TxIn.SEQUENCE_FINAL)

    public fun toSignedTxIn(): TxIn? {
        var signed = toUnsignedTxIn()
        if (finalScriptSig == null && finalScriptWitness == null) return null
        if (finalScriptSig != null) signed = signed.updateSignatureScript(finalScriptSig)
        if (finalScriptWitness != null) signed = signed.updateWitness(finalScriptWitness)
        return signed
    }

    public fun hasSignatures(): Boolean =
        finalScriptSig != null || finalScriptWitness != null || partialSignature.isNotEmpty() || taprootKeySignature != null || taprootScriptSignature.isNotEmpty()

    public fun getUtxo(): Either<PsbtError, TxOut> {
        return when {
            nonWitnessUtxo != null -> {
                if (nonWitnessUtxo.txid != previousTxId) return Either.Left(PsbtError.MissingInputs("non-witness UTXO does not match previous tx id or previous tx output index"))
                if (previousOutputIndex >= nonWitnessUtxo.txOut.size) return Either.Left(PsbtError.MissingInputs("non-witness UTXO does not match previous tx id or previous tx output index"))
                Either.Right(nonWitnessUtxo.txOut[previousOutputIndex.toInt()])
            }

            witnessUtxo != null -> Either.Right(witnessUtxo)
            else -> Either.Left(PsbtError.MissingInputs("missing UTXO)"))
        }
    }

    internal fun merge(input: Input) = Input(
        psbtVersion = psbtVersion, previousTxId = previousTxId, previousOutputIndex = previousOutputIndex,
        nonWitnessUtxo = nonWitnessUtxo ?: input.nonWitnessUtxo,
        witnessUtxo = witnessUtxo ?: input.witnessUtxo,
        partialSignature = partialSignature + input.partialSignature,
        ripemd160Preimages = ripemd160Preimages + input.ripemd160Preimages,
        sha256Preimages = sha256Preimages + input.sha256Preimages,
        hash160Preimages = hash160Preimages + input.hash160Preimages,
        hash256Preimages = hash256Preimages + input.hash256Preimages,
        sigHashType = sigHashType ?: input.sigHashType,
        redeemScript = redeemScript ?: input.redeemScript,
        witnessScript = witnessScript ?: input.witnessScript,
        bip32Derivation = bip32Derivation + input.bip32Derivation,
        finalScriptSig = finalScriptSig ?: input.finalScriptSig,
        finalScriptWitness = finalScriptWitness ?: input.finalScriptWitness,
        timeLocktime = timeLocktime ?: input.timeLocktime,
        heightLockTime = heightLockTime ?: input.heightLockTime,
        taprootKeySignature = taprootKeySignature ?: input.taprootKeySignature,
        taprootScriptSignature = taprootScriptSignature + input.taprootScriptSignature,
        taprootLeafScript = taprootLeafScript + input.taprootLeafScript,
        taprootBip32Derivation = taprootBip32Derivation + input.taprootBip32Derivation,
        taprootInternalKey = taprootInternalKey ?: input.taprootInternalKey,
        taprootMerkleRoot = taprootMerkleRoot ?: input.taprootMerkleRoot,
        sequence = sequence ?: input.sequence,
        proprietary = proprietary + input.proprietary,
        unknown = unknown + input.unknown,
    )

    internal fun write(output: IoOutput): IoOutput {
        nonWitnessUtxo?.let { output.writeKeyValue(PSBT_IN_NON_WITNESS_UTXO, byteArrayOf(), Transaction.write(it)) }
        witnessUtxo?.let { output.writeKeyValue(PSBT_IN_WITNESS_UTXO, byteArrayOf(), TxOut.write(it)) }
        if (finalScriptSig == null && finalScriptWitness == null) {
            partialSignature.entries.forEach { entry ->
                output.writeKeyValue(PSBT_IN_PARTIAL_SIG, entry.key.value.toByteArray(), entry.value.toByteArray())
            }
            sigHashType?.let { output.writeInt32(PSBT_IN_SIGHASH, it) }
            redeemScript?.let { output.writeKeyValue(PSBT_IN_REDEEMSCRIPT, byteArrayOf(), it.toByteArray()) }
            witnessScript?.let { output.writeKeyValue(PSBT_IN_WITNESSSCRIPT, byteArrayOf(), it.toByteArray()) }
            bip32Derivation.entries.sortedWith { a, b -> LexicographicalOrdering.compare(a.key, b.key) }.forEach { entry ->
                output.writeKeyValue(PSBT_IN_BIP32_DERIVATION, entry.key.value.toByteArray(), entry.value.write())
            }
            ripemd160Preimages.map { Crypto.ripemd160(it).byteVector() to it }.sortedWith { a, b -> if (a.first == b.first) 0 else if (isLessThan(a.first, b.first)) -1 else 1 }.forEach {
                output.writeKeyValue(PSBT_IN_RIPEMD160, it.first.toByteArray(), it.second.toByteArray())
            }
            sha256Preimages.map { Crypto.sha256(it).byteVector() to it }.sortedWith { a, b -> if (a.first == b.first) 0 else if (isLessThan(a.first, b.first)) -1 else 1 }.forEach {
                output.writeKeyValue(PSBT_IN_SHA256, it.first.toByteArray(), it.second.toByteArray())
            }
            hash160Preimages.map { Crypto.hash160(it).byteVector() to it }.sortedWith { a, b -> if (a.first == b.first) 0 else if (isLessThan(a.first, b.first)) -1 else 1 }.forEach {
                output.writeKeyValue(PSBT_IN_HASH160, it.first.toByteArray(), it.second.toByteArray())
            }
            hash256Preimages.map { Crypto.hash256(it).byteVector() to it }.sortedWith { a, b -> if (a.first == b.first) 0 else if (isLessThan(a.first, b.first)) -1 else 1 }.forEach {
                output.writeKeyValue(PSBT_IN_HASH256, it.first.toByteArray(), it.second.toByteArray())
            }
            taprootKeySignature?.let { output.writeKeyValue(PSBT_IN_TAP_KEY_SIG, byteArrayOf(), it.toByteArray()) }
            taprootScriptSignature.entries.forEach { entry ->
                val typeAndData = run {
                    val buffer = ByteArrayOutput()
                    buffer.write(entry.key.first.value)
                    buffer.write(entry.key.second)
                    buffer.toByteArray()
                }
                output.writeKeyValue(PSBT_IN_TAP_SCRIPT_SIG, typeAndData, entry.value.toByteArray())
            }
            taprootLeafScript.entries.forEach { entry ->
                output.writeKeyValue(PSBT_IN_TAP_LEAF_SCRIPT, entry.key.toByteArray(), entry.value.toByteArray())
            }
            taprootBip32Derivation.entries.sortedWith { a, b -> LexicographicalOrdering.compare(a.key, b.key) }.forEach { entry ->
                output.writeKeyValue(PSBT_IN_TAP_BIP32_DERIVATION, entry.key.value.toByteArray(), entry.value.write())
            }
            taprootInternalKey?.let { output.writeKeyValue(PSBT_IN_TAP_INTERNAL_KEY, byteArrayOf(), it.value.toByteArray()) }
            taprootMerkleRoot?.let { output.writeKeyValue(PSBT_IN_TAP_MERKLE_ROOT, byteArrayOf(), it.toByteArray()) }
        }
        finalScriptSig?.let { output.writeKeyValue(PSBT_IN_SCRIPTSIG, byteArrayOf(), it.toByteArray()) }
        finalScriptWitness?.let { output.writeKeyValue(PSBT_IN_SCRIPTWITNESS, byteArrayOf(), ScriptWitness.write(it)) }

        if (psbtVersion >= 2) {
            output.writeKeyValue(PSBT_IN_PREVIOUS_TXID, byteArrayOf(), TxHash(previousTxId).value.toByteArray())
            output.writeInt32(PSBT_IN_OUTPUT_INDEX, previousOutputIndex.toInt())
            sequence?.let { output.writeInt32(PSBT_IN_SEQUENCE, (it and 0xFFFFFFFF).toInt()) }
            timeLocktime?.let { output.writeInt32(PSBT_IN_REQUIRED_TIME_LOCKTIME, it.toInt()) }
            heightLockTime?.let { output.writeInt32(PSBT_IN_REQUIRED_HEIGHT_LOCKTIME, it.toInt()) }
        }
        proprietary.forEach { output.writeGeneric(it) }
        unknown.forEach { output.writeGeneric(it) }
        BtcSerializer.writeVarint(0, output)
        return output
    }

    internal companion object {
        fun read(input: IoInput, template: Input): Input {
            var previousTxId: TxId = template.previousTxId
            var previousOutputIndex = template.previousOutputIndex
            var nonWitnessUtxo: Transaction? = null
            var witnessUtxo: TxOut? = null
            val partialSignature = mutableMapOf<PublicKey, ByteVector>()
            var sigHashType: Int? = null
            var redeemScript: ByteVector? = null
            val ripemd160Preimages = mutableSetOf<ByteVector>()
            val sha256Preimages = mutableSetOf<ByteVector>()
            val hash160Preimages = mutableSetOf<ByteVector>()
            val hash256Preimages = mutableSetOf<ByteVector>()
            var witnessScript: ByteVector? = null
            val bip32Derivation = mutableMapOf<PublicKey, PublicKeyOrigin>()
            var finalScriptSig: ByteVector? = null
            var finalScriptWitness: ScriptWitness? = null
            var timeLocktime: Long? = null
            var heightLockTime: Long? = null
            var taprootKeySignature: ByteVector? = null
            val taprootScriptSignature = mutableMapOf<Pair<XonlyPublicKey, ByteVector32>, ByteVector>()
            val taprootLeafScript = mutableMapOf<ByteVector, ByteVector>()
            val taprootBip32Derivation = mutableMapOf<XonlyPublicKey, XonlyPublicKeyOrigin>()
            var taprootInternalKey: XonlyPublicKey? = null
            var taprootMerkleRoot: ByteVector32? = null
            var sequence: Long? = template.sequence
            val proprietary = mutableSetOf<Generic>()
            val unknown = mutableSetOf<Generic>()

            val currentKeys = mutableSetOf<ByteVector>()
            var foundPreviousTxId = false
            var foundPreviousOutputIndex = false
            val mapType = PsbtError.MapType.INPUT

            while (true) {
                val keyLength = input.readCompact()
                if (keyLength == 0) {
                    if (template.psbtVersion >= 2) {
                        ensure(foundPreviousTxId) { PsbtError.ParseError("Previous TXID is required in PSBTv2", mapType, PSBT_IN_PREVIOUS_TXID) }
                        ensure(foundPreviousOutputIndex) { PsbtError.ParseError("Previous output's index is required in PSBTv2", mapType, PSBT_IN_OUTPUT_INDEX) }
                    }
                    // once we're here psbtInput.previousTxId and psbtInput.previousOutputIndex have either been read from the input stream (v2) or where provided by the global unsigned tx (v0)
                    if (nonWitnessUtxo != null) {
                        ensure(previousOutputIndex < nonWitnessUtxo.txOut.size) { PsbtError.ParseError("non-witness utxo does not match outpoint") }
                        ensure(previousTxId == nonWitnessUtxo.txid) { PsbtError.ParseError("non-witness utxo does not match outpoint") }
                        if (witnessUtxo != null) {
                            ensure(witnessUtxo == nonWitnessUtxo.txOut[previousOutputIndex.toInt()]) { PsbtError.ParseError("witness utxo and non-witness utxo mismatch") }
                        }
                    }
                    // special case for pay-to-anchor that can be spent with an empty witness, bitcoin core will not provide a final witness script (because it is not needed) so we just "sign" it with an empty stack
                    if (witnessUtxo != null && witnessUtxo.publicKeyScript == Script.write(Script.pay2anchor).byteVector()) finalScriptWitness = Script.witnessPay2anchor
                    if (nonWitnessUtxo != null && nonWitnessUtxo.txOut[previousOutputIndex.toInt()].publicKeyScript == Script.write(Script.pay2anchor).byteVector()) finalScriptWitness = Script.witnessPay2anchor
                    return Input(
                        psbtVersion = template.psbtVersion,
                        previousTxId,
                        previousOutputIndex,
                        nonWitnessUtxo,
                        witnessUtxo,
                        partialSignature,
                        ripemd160Preimages,
                        sha256Preimages,
                        hash160Preimages,
                        hash256Preimages,
                        sigHashType,
                        redeemScript,
                        witnessScript,
                        bip32Derivation,
                        finalScriptSig,
                        finalScriptWitness,
                        timeLocktime,
                        heightLockTime,
                        taprootKeySignature,
                        taprootScriptSignature,
                        taprootLeafScript,
                        taprootBip32Derivation,
                        taprootInternalKey,
                        taprootMerkleRoot,
                        sequence,
                        proprietary,
                        unknown,
                    )
                }
                val typeAndDataBuffer = input.readNBytes(keyLength)!!
                val typeAndData = ByteArrayInput(typeAndDataBuffer)
                val keyType = BtcSerializer.varint(typeAndData).toInt()
                val keyData = typeAndData.readNBytes(typeAndData.availableBytes)!!
                ensure(!currentKeys.contains(typeAndDataBuffer.byteVector())) { PsbtError.ParseError("duplicate key", mapType, keyType) }
                currentKeys.add(typeAndDataBuffer.byteVector())

                fun readPublicKey(): PublicKey {
                    ensure(isPubKeyValid(keyData)) { PsbtError.ParseError("invalid public key", mapType, keyType) }
                    return PublicKey.parse(keyData)
                }

                fun readXonlyPublicKey(): XonlyPublicKey {
                    ensure(keyData.size == 32) { PsbtError.ParseError("invalid x-only public key", mapType, keyType) }
                    return XonlyPublicKey(ByteVector32(keyData))
                }

                when (keyType) {
                    PSBT_IN_NON_WITNESS_UTXO -> {
                        ensure(keyData.isEmpty()) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                        val tx = Transaction.read(input.readBlob())
                        nonWitnessUtxo = tx
                    }

                    PSBT_IN_WITNESS_UTXO -> {
                        ensure(keyData.isEmpty()) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                        witnessUtxo = TxOut.read(input.readBlob())
                    }

                    PSBT_IN_PARTIAL_SIG -> {
                        partialSignature[readPublicKey()] = input.readBlob().byteVector()
                    }

                    PSBT_IN_SIGHASH -> {
                        ensure(keyData.isEmpty()) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                        ensure(input.readCompact() == 4) { PsbtError.ParseError("key data must be a uint32 value", mapType, keyType) }
                        sigHashType = Pack.int32LE(input)
                    }

                    PSBT_IN_REDEEMSCRIPT -> {
                        ensure(keyData.isEmpty()) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                        redeemScript = input.readBlob().byteVector()
                    }

                    PSBT_IN_SCRIPTSIG -> {
                        ensure(keyData.isEmpty()) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                        finalScriptSig = input.readBlob().byteVector()
                    }

                    PSBT_IN_WITNESSSCRIPT -> {
                        ensure(keyData.isEmpty()) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                        witnessScript = input.readBlob().byteVector()
                    }

                    PSBT_IN_BIP32_DERIVATION -> {
                        bip32Derivation[readPublicKey()] = PublicKeyOrigin.read(input)
                    }

                    PSBT_IN_SCRIPTWITNESS -> {
                        ensure(keyData.isEmpty()) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                        finalScriptWitness = ScriptWitness.read(input.readBlob())
                    }

                    PSBT_IN_RIPEMD160 -> {
                        val p = input.readBlob().byteVector()
                        ensure(Crypto.ripemd160(p).contentEquals(keyData)) { PsbtError.ParseError("preimage does not match hash", mapType, keyType) }
                        ripemd160Preimages.add(p)
                    }

                    PSBT_IN_SHA256 -> {
                        val p = input.readBlob().byteVector()
                        ensure(Crypto.sha256(p).contentEquals(keyData)) { PsbtError.ParseError("preimage does not match hash", mapType, keyType) }
                        sha256Preimages.add(p)
                    }

                    PSBT_IN_HASH160 -> {
                        val p = input.readBlob().byteVector()
                        ensure(Crypto.hash160(p).contentEquals(keyData)) { PsbtError.ParseError("preimage does not match hash", mapType, keyType) }
                        hash160Preimages.add(p)
                    }

                    PSBT_IN_HASH256 -> {
                        val p = input.readBlob().byteVector()
                        ensure(Crypto.hash256(p).contentEquals(keyData)) { PsbtError.ParseError("preimage does not match hash", mapType, keyType) }
                        hash256Preimages.add(p)
                    }

                    PSBT_IN_PREVIOUS_TXID -> {
                        ensure(keyData.isEmpty()) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                        ensure(template.psbtVersion >= 2) { PsbtError.ParseError("Previous txid is not allowed in PSBTv0", mapType, keyType) }
                        foundPreviousTxId = true
                        previousTxId = TxId(TxHash(input.readBlob()))
                    }

                    PSBT_IN_OUTPUT_INDEX -> {
                        ensure(keyData.isEmpty()) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                        ensure(template.psbtVersion >= 2) { PsbtError.ParseError("Previous output index is not allowed in PSBTv0", mapType, keyType) }
                        foundPreviousOutputIndex = true
                        previousOutputIndex = input.readInt32().toUInt().toLong()
                    }

                    PSBT_IN_SEQUENCE -> {
                        ensure(keyData.isEmpty()) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                        ensure(template.psbtVersion >= 2) { PsbtError.ParseError("sequence is not allowed in PSBTv0", mapType, keyType) }
                        sequence = input.readInt32().toUInt().toLong()
                    }

                    PSBT_IN_REQUIRED_TIME_LOCKTIME -> {
                        ensure(keyData.isEmpty()) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                        ensure(template.psbtVersion >= 2) { PsbtError.ParseError("time locktime is not allowed in PSBTv0", mapType, keyType) }
                        val lockTime = input.readInt32().toUInt().toLong()
                        ensure(lockTime >= Transaction.LOCKTIME_THRESHOLD) { PsbtError.ParseError("Required time based locktime is invalid (less than 500000000)", mapType, keyType) }
                        timeLocktime = lockTime
                    }

                    PSBT_IN_REQUIRED_HEIGHT_LOCKTIME -> {
                        ensure(keyData.isEmpty()) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                        ensure(template.psbtVersion >= 2) { PsbtError.ParseError("height locktime is not allowed in PSBTv0", mapType, keyType) }
                        val lockTime = input.readInt32().toUInt().toLong()
                        ensure(lockTime < Transaction.LOCKTIME_THRESHOLD) { PsbtError.ParseError("Required height based locktime is invalid (greater than or equal to 500000000)", mapType, keyType) }
                        ensure(lockTime != 0L) { PsbtError.ParseError("Required height based locktime is invalid (0)", mapType, keyType) }
                        heightLockTime = lockTime
                    }

                    PSBT_IN_TAP_KEY_SIG -> {
                        ensure(keyData.isEmpty()) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                        val sig = input.readBlob()
                        ensure(sig.size == 64 || sig.size == 65) { PsbtError.ParseError("invalid taproot key signature", mapType, keyType) }
                        taprootKeySignature = sig.byteVector()
                    }

                    PSBT_IN_TAP_SCRIPT_SIG -> {
                        ensure(keyData.size == 64) { PsbtError.ParseError("PSBT_IN_TAP_SCRIPT_SIG key must be 64 bytes", mapType, keyType) }
                        val pub = XonlyPublicKey(keyData.copyOfRange(0, 32).byteVector32())
                        val leaf = keyData.copyOfRange(32, 64).byteVector32()
                        val sig = input.readBlob()
                        ensure(sig.size == 64 || sig.size == 65) { PsbtError.ParseError("invalid taproot script signature", mapType, keyType) }
                        taprootScriptSignature[Pair(pub, leaf)] = sig.byteVector()
                    }

                    PSBT_IN_TAP_LEAF_SCRIPT -> {
                        val controblock = keyData.byteVector()
                        ensure((controblock.size() - 33).mod(32) == 0) { PsbtError.ParseError("invalid control block size", mapType, keyType) }
                        ensure((controblock.size() - 33) / 32 in 0..128) { PsbtError.ParseError("invalid control block size", mapType, keyType) }
                        taprootLeafScript[controblock] = input.readBlob().byteVector()
                    }

                    PSBT_IN_TAP_BIP32_DERIVATION -> {
                        taprootBip32Derivation[readXonlyPublicKey()] = XonlyPublicKeyOrigin.read(input)
                    }

                    PSBT_IN_TAP_INTERNAL_KEY -> {
                        ensure(keyData.isEmpty()) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                        val blob = input.readBlob().also { ensure(it.size == 32) { PsbtError.ParseError("internal key must be 32 bytes", mapType, keyType) } }
                        taprootInternalKey = XonlyPublicKey(blob.byteVector32())
                    }

                    PSBT_IN_TAP_MERKLE_ROOT -> {
                        ensure(keyData.isEmpty()) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                        val blob = input.readBlob().also { ensure(it.size == 32) { PsbtError.ParseError("merkle root must be 32 bytes", mapType, keyType) } }
                        taprootMerkleRoot = blob.byteVector32()
                    }

                    PSBT_IN_PROPRIETARY -> {
                        proprietary.add(Generic(PSBT_IN_PROPRIETARY, keyData.byteVector(), input.readBlob().byteVector()))
                    }

                    else -> {
                        unknown.add(Generic(keyType, keyData.byteVector(), input.readBlob().byteVector()))
                    }
                }
            }
        }
    }
}

/**
 * PSBT Output
 */
public data class Output(
    val psbtVersion: Int,
    val amount: Satoshi = Satoshi(0),
    val script: ByteVector = ByteVector.empty,
    val redeemScript: ByteVector? = null,
    val witnessScript: ByteVector? = null,
    val bip32Derivation: Map<PublicKey, PublicKeyOrigin> = mapOf(),
    val taprootInternalKey: XonlyPublicKey? = null,
    val taprootTree: ScriptTree? = null,
    val taprootBip32Derivation: Map<XonlyPublicKey, XonlyPublicKeyOrigin> = mapOf(),
    val proprietary: Set<Generic> = setOf(),
    val unknown: Set<Generic> = setOf(),
) {
    init {
        ensure(amount >= Satoshi(0) && amount <= Satoshi.MAX_MONEY) { PsbtError.ParseError("invalid amount") }
    }

    public val txOut: TxOut = TxOut(amount = amount, publicKeyScript = script)

    internal fun merge(output: Output): Output = Output(
        psbtVersion = psbtVersion, amount = if (amount == Satoshi(0)) output.amount else amount, script = if (script.isEmpty()) output.script else script,
        redeemScript = redeemScript ?: output.redeemScript,
        witnessScript = witnessScript ?: output.witnessScript,
        bip32Derivation = bip32Derivation + output.bip32Derivation,
        taprootInternalKey = taprootInternalKey ?: output.taprootInternalKey,
        taprootTree = taprootTree ?: output.taprootTree,
        taprootBip32Derivation = taprootBip32Derivation + output.taprootBip32Derivation,
        proprietary = proprietary + output.proprietary,
        unknown = unknown + output.unknown,
    )

    internal fun write(output: IoOutput): IoOutput {
        redeemScript?.let {
            output.writeKeyValue(PSBT_OUT_REDEEMSCRIPT, byteArrayOf(), it.toByteArray())
        }
        witnessScript?.let {
            output.writeKeyValue(PSBT_OUT_WITNESSSCRIPT, byteArrayOf(), it.toByteArray())
        }
        bip32Derivation.entries.sortedWith { a, b -> LexicographicalOrdering.compare(a.key, b.key) }.forEach { entry ->
            output.writeKeyValue(PSBT_OUT_BIP32_DERIVATION, entry.key.value.toByteArray(), entry.value.write())
        }
        if (psbtVersion >= 2) {
            output.writeKeyValue(PSBT_OUT_AMOUNT, byteArrayOf(), BtcSerializer.writeUInt64(amount.toULong()))
            output.writeKeyValue(PSBT_OUT_SCRIPT, byteArrayOf(), script.toByteArray())
        }
        proprietary.forEach { output.writeGeneric(it) }
        taprootInternalKey?.let {
            output.writeKeyValue(PSBT_OUT_TAP_INTERNAL_KEY, byteArrayOf(), it.value.toByteArray())
        }
        taprootTree?.let {
            output.writeKeyValue(PSBT_OUT_TAP_TREE, byteArrayOf(), it.write())
        }
        taprootBip32Derivation.entries.sortedWith { a, b -> LexicographicalOrdering.compare(a.key, b.key) }.forEach { entry ->
            output.writeKeyValue(PSBT_OUT_TAP_BIP32_DERIVATION, entry.key.value.toByteArray(), entry.value.write())
        }
        unknown.forEach { output.writeGeneric(it) }
        BtcSerializer.writeVarint(0, output)
        return output
    }

    internal companion object {
        fun read(input: IoInput, template: Output): Output {
            var amount: Satoshi = template.amount
            var script = template.script
            var redeemScript = template.redeemScript
            var witnessScript = template.witnessScript
            val bip32Derivation = mutableMapOf<PublicKey, PublicKeyOrigin>()
            var taprootInternalKey: XonlyPublicKey? = null
            var taprootTree: ScriptTree? = null
            val taprootBip32Derivation = mutableMapOf<XonlyPublicKey, XonlyPublicKeyOrigin>()
            val proprietary = mutableSetOf<Generic>()
            val unknown = mutableSetOf<Generic>()
            var foundAmount = false
            var foundScript = false
            val currentKeys = mutableSetOf<ByteVector>()
            val mapType = PsbtError.MapType.OUTPUT

            while (true) {
                val keyLength = input.readCompact()
                if (keyLength == 0) {
                    if (template.psbtVersion >= 2) {
                        ensure(foundAmount) { PsbtError.ParseError("missing key", mapType, PSBT_OUT_AMOUNT) }
                        ensure(foundScript) { PsbtError.ParseError("missing key", mapType, PSBT_OUT_SCRIPT) }
                    }
                    return Output(template.psbtVersion, amount, script, redeemScript, witnessScript, bip32Derivation, taprootInternalKey, taprootTree, taprootBip32Derivation, proprietary, unknown)
                }
                val typeAndDataBuffer = input.readNBytes(keyLength)!!
                val typeAndData = ByteArrayInput(typeAndDataBuffer)
                val keyType = BtcSerializer.varint(typeAndData).toInt()
                val keyData = typeAndData.readNBytes(typeAndData.availableBytes)!!
                ensure(!currentKeys.contains(typeAndDataBuffer.byteVector())) { PsbtError.ParseError("duplicate key", mapType, keyType) }
                currentKeys.add(typeAndDataBuffer.byteVector())

                fun readXonlyPublicKey(): XonlyPublicKey {
                    ensure(keyData.size == 32) { PsbtError.ParseError("invalid x-only public key", mapType, keyType) }
                    return XonlyPublicKey(ByteVector32(keyData))
                }

                when (keyType) {
                    PSBT_OUT_REDEEMSCRIPT -> {
                        ensure(keyData.isEmpty()) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                        redeemScript = input.readBlob().byteVector()
                    }

                    PSBT_OUT_WITNESSSCRIPT -> {
                        ensure(keyData.isEmpty()) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                        witnessScript = input.readBlob().byteVector()
                    }

                    PSBT_OUT_BIP32_DERIVATION -> {
                        ensure(isPubKeyValid(keyData)) { PsbtError.ParseError("invalid public key", mapType, keyType) }
                        val pub = PublicKey.parse(keyData)
                        bip32Derivation[pub] = PublicKeyOrigin.read(input)
                    }

                    PSBT_OUT_AMOUNT -> {
                        ensure(keyData.isEmpty()) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                        ensure(template.psbtVersion >= 2) { PsbtError.ParseError("amount is not allowed in PSBTv0", mapType, keyType) }
                        ensure(input.readCompact() == 8) { PsbtError.ParseError("expected value size to be 8 bytes", mapType, keyType) }
                        foundAmount = true
                        amount = uint64(input).toLong().toSatoshi()
                    }

                    PSBT_OUT_SCRIPT -> {
                        ensure(keyData.isEmpty()) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                        ensure(template.psbtVersion >= 2) { PsbtError.ParseError("script is not allowed in PSBTv0", mapType, keyType) }
                        foundScript = true
                        script = input.readBlob().byteVector()
                    }

                    PSBT_OUT_TAP_INTERNAL_KEY -> {
                        ensure(keyData.isEmpty()) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                        val blob = input.readBlob().also { ensure(it.size == 32) { PsbtError.ParseError("internal key must be 32 bytes", mapType, keyType) } }
                        taprootInternalKey = XonlyPublicKey(blob.byteVector32())
                    }

                    PSBT_OUT_TAP_TREE -> {
                        ensure(keyData.isEmpty()) { PsbtError.ParseError("key data must be empty", mapType, keyType) }
                        val blob = input.readBlob()
                        val tree = ScriptTree.read(ByteArrayInput(blob))
                        taprootTree = tree
                    }

                    PSBT_OUT_TAP_BIP32_DERIVATION -> {
                        taprootBip32Derivation[readXonlyPublicKey()] = XonlyPublicKeyOrigin.read(input)
                    }

                    PSBT_OUT_PROPRIETARY -> {
                        proprietary.add(Generic(PSBT_OUT_PROPRIETARY, keyData.byteVector(), input.readBlob().byteVector()))
                    }

                    else -> {
                        unknown.add(Generic(keyType, keyData.byteVector(), input.readBlob().byteVector()))
                    }
                }
            }
        }
    }
}

internal fun IoInput.readCompact() = BtcSerializer.varint(this).toInt()

internal fun IoInput.readBlob(): ByteArray = this.readNBytes(this.readCompact())!!

internal fun IoInput.readInt32(): Int {
    require(this.readCompact() == 4) { "int32 expects 4 bytes" }
    return Pack.int32LE(this)
}

internal fun IoInput.readUint8(): Int {
    require(this.readCompact() == 1) { "uint8 expects 1 bytes" }
    return this.read()
}

internal fun IoOutput.writeBlob(blob: ByteArray) {
    BtcSerializer.writeVarint(blob.size, this)
    this.write(blob)
}

internal fun IoOutput.writeKeyValue(keyType: Int, keyData: ByteArray, value: ByteArray): IoOutput {
    val typeAndData = run {
        val buffer = ByteArrayOutput()
        BtcSerializer.writeVarint(keyType, buffer)
        buffer.write(keyData)
        buffer.toByteArray()
    }
    this.writeBlob(typeAndData)
    this.writeBlob(value)
    return this
}

internal fun IoOutput.writeCompact(keyType: Int, value: Int) = writeKeyValue(keyType, byteArrayOf(), run {
    val bos = ByteArrayOutput()
    BtcSerializer.writeVarint(value, bos)
    bos.toByteArray()
})

internal fun IoOutput.writeInt32(keyType: Int, value: Int) = writeKeyValue(keyType, byteArrayOf(), Pack.writeInt32LE(value))

internal fun IoOutput.writeGeneric(generic: Generic) = writeKeyValue(generic.keyType, generic.keyData.toByteArray(), generic.value.toByteArray())

// @formatter:off
public const val PSBT_GLOBAL_UNSIGNED_TX:Int = 0x00
public const val PSBT_GLOBAL_XPUB:Int = 0x01
public const val PSBT_GLOBAL_TX_VERSION:Int = 0x02
public const val PSBT_GLOBAL_FALLBACK_LOCKTIME:Int = 0x03
public const val PSBT_GLOBAL_INPUT_COUNT:Int = 0x04
public const val PSBT_GLOBAL_OUTPUT_COUNT:Int = 0x05
public const val PSBT_GLOBAL_TX_MODIFIABLE:Int = 0x06
public const val PSBT_GLOBAL_VERSION:Int = 0xFB
public const val PSBT_GLOBAL_PROPRIETARY:Int = 0xFC

// Input types
public const val PSBT_IN_NON_WITNESS_UTXO:Int = 0x00
public const val PSBT_IN_WITNESS_UTXO:Int = 0x01
public const val PSBT_IN_PARTIAL_SIG:Int = 0x02
public const val PSBT_IN_SIGHASH:Int = 0x03
public const val PSBT_IN_REDEEMSCRIPT:Int = 0x04
public const val PSBT_IN_WITNESSSCRIPT:Int = 0x05
public const val PSBT_IN_BIP32_DERIVATION:Int = 0x06
public const val PSBT_IN_SCRIPTSIG:Int = 0x07
public const val PSBT_IN_SCRIPTWITNESS:Int = 0x08
public const val PSBT_IN_RIPEMD160:Int = 0x0A
public const val PSBT_IN_SHA256:Int = 0x0B
public const val PSBT_IN_HASH160:Int = 0x0C
public const val PSBT_IN_HASH256:Int = 0x0D
public const val PSBT_IN_PREVIOUS_TXID:Int = 0x0e
public const val PSBT_IN_OUTPUT_INDEX:Int = 0x0f
public const val PSBT_IN_SEQUENCE:Int = 0x10
public const val PSBT_IN_REQUIRED_TIME_LOCKTIME:Int = 0x11
public const val PSBT_IN_REQUIRED_HEIGHT_LOCKTIME:Int = 0x12
public const val PSBT_IN_TAP_KEY_SIG:Int = 0x13
public const val PSBT_IN_TAP_SCRIPT_SIG:Int = 0x14
public const val PSBT_IN_TAP_LEAF_SCRIPT:Int = 0x15
public const val PSBT_IN_TAP_BIP32_DERIVATION:Int = 0x16
public const val PSBT_IN_TAP_INTERNAL_KEY:Int = 0x17
public const val PSBT_IN_TAP_MERKLE_ROOT:Int = 0x18
public const val PSBT_IN_MUSIG2_PARTICIPANT_PUBKEYS:Int = 0x1a
public const val PSBT_IN_MUSIG2_PUB_NONCE:Int = 0x1b
public const val PSBT_IN_MUSIG2_PARTIAL_SIG:Int = 0x1c
public const val PSBT_IN_PROPRIETARY:Int = 0xFC

// Output types
public const val PSBT_OUT_REDEEMSCRIPT:Int = 0x00
public const val PSBT_OUT_WITNESSSCRIPT:Int = 0x01
public const val PSBT_OUT_BIP32_DERIVATION:Int = 0x02
public const val PSBT_OUT_AMOUNT:Int = 0x03
public const val PSBT_OUT_SCRIPT:Int = 0x04
public const val PSBT_OUT_TAP_INTERNAL_KEY:Int = 0x05
public const val PSBT_OUT_TAP_TREE:Int = 0x06
public const val PSBT_OUT_TAP_BIP32_DERIVATION:Int = 0x07
public const val PSBT_OUT_MUSIG2_PARTICIPANT_PUBKEYS:Int = 0x08
public const val PSBT_OUT_PROPRIETARY:Int = 0xFC
// @formatter:on

public sealed class PsbtError {
    public abstract val message: String

    public enum class MapType {
        GLOBAL, INPUT, OUTPUT
    }

    public data class ParseError(override val message: String, val mapType: MapType? = null, val keyType: Int? = null) : PsbtError()
    public data class MissingInputs(override val message: String) : PsbtError()
    public data class UpdateError(override val message: String) : PsbtError()
    public data class SigningError(override val message: String) : PsbtError()
    public data class ExtractError(override val message: String) : PsbtError()
    public data class GenericError(val e: Exception) : PsbtError() {
        override val message: String = e.toString()
    }
}

public class PsbtException(public val error: PsbtError) : RuntimeException(error.message)

private inline fun ensure(condition: Boolean, reason: () -> PsbtError) {
    if (!condition) throw PsbtException(reason())
}

private inline fun <T> psbtRun(f: () -> T): Either<PsbtError, T> = try {
    Either.Right(f())
} catch (e: PsbtException) {
    Either.Left(e.error)
} catch (e: Exception) {
    Either.Left(PsbtError.GenericError(e))
}
