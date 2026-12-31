import VerifyInitialMessage
import VerifyInitialPublicKey
import ReadBufferExt

/-! UNTESTED. Full input readback for verify: reading each of the three input buffers of the
initial verify state returns the original typed value, by byte reconstruction from the three
per-byte load lemmas. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem initialState_verify_readBuffer_signature (submission : Submission)
    (input : Input submission.sizes .verify)
    (h : LayoutValid submission.layout submission.sizes (submission.image .verify)) :
    readBuffer (initialState submission .verify input) submission.layout.signature
      submission.sizes.signature = input.2.2 :=
  readBuffer_eq_of_bytes _ _ _ _ fun j hj =>
    initialState_verify_getByte_signature submission input h j hj

theorem initialState_verify_readBuffer_publicKey (submission : Submission)
    (input : Input submission.sizes .verify)
    (h : LayoutValid submission.layout submission.sizes (submission.image .verify))
    (hps : DisjointBuffers (submission.layout.publicKey, 16)
      (submission.layout.signature, submission.sizes.signature)) :
    readBuffer (initialState submission .verify input) submission.layout.publicKey 16 =
      input.2.1 :=
  readBuffer_eq_of_bytes _ _ _ _ fun j hj =>
    initialState_verify_getByte_publicKey submission input h hps j hj

theorem initialState_verify_readBuffer_message (submission : Submission)
    (input : Input submission.sizes .verify)
    (h : LayoutValid submission.layout submission.sizes (submission.image .verify))
    (hmp : DisjointBuffers (submission.layout.message, 32) (submission.layout.publicKey, 16))
    (hms : DisjointBuffers (submission.layout.message, 32)
      (submission.layout.signature, submission.sizes.signature)) :
    readBuffer (initialState submission .verify input) submission.layout.message 32 =
      input.1 :=
  readBuffer_eq_of_bytes _ _ _ _ fun j hj =>
    initialState_verify_getByte_message submission input h hmp hms j hj

#print axioms initialState_verify_readBuffer_signature
end ShrincsGolfCandidate.S2795.Machine.Base

-- rss41001
