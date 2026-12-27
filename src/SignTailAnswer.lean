import SignTailNonce
import WirePackSalt

/-! Statement and proofs; built by the lead before landing.

The first HASH of the verifier on the issued tail bytes is the signer's indexed answer. The salt of
the issued signature is the live nonce of the attached entry, the verifier reads it from the packed
bytes, and the message query of that nonce is the indexed query of the signer, at the position
`2^25 - (n+1)` of the stream of the entry. The hash equality is stated at `BitVec 256` throughout,
as in `VerifierAnswerEq`. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

theorem answer_indexed {p : Place} {a : BitVec 256} {old d s t v : MachineState}
    {f : Records p a old d s} {h : Hash} {sig : Wire.Sig2752 (PathWire.profile p)} {cost : Nat}
    (tl : Records.Tail f h t sig v cost) (w : HeadTrail f.prior) (z : Blank d)
    {entry : MachineState} {n b : Nat} (hit : AttachedEntry entry h old d n b a p)
    (input : ShrincsGolf.Input size .verify) (hin : input.2.2 = Wire.pack sig)
    (loaded : Loop.Loaded entry input.1) (hn : n < 2^25) :
    @Eq (BitVec 256) (Verifier.Locate.answer h input)
      (h (Alias29.Contest.SaltWire.index entry h (2^25 - (n+1)))) := by
  have hs := salt_issued tl w z hit
  have cast : ((sig.salt.val : Nat) : Alias29.Contest.SaltWire.Salt) =
      Loop.nonce (Loop.baseOf entry h) (2^25) n := by
    rw [hs]
    exact ZMod.natCast_zmod_val _
  have e : SaltReader.salt input.2.2 0 64 64 28 = Loop.nonce (Loop.baseOf entry h) (2^25) n :=
    (congrArg (fun z => SaltReader.salt z 0 64 64 28) hin).trans
      ((Verifier.Locate.salt_pack_cast sig).trans cast)
  refine (Verifier.Locate.answer_eq h input _ e).trans ?_
  have idx := Loop.nonce_index loaded (by norm_num) h n hn
  rw [idx]

#print axioms answer_indexed
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
