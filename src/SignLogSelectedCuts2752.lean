import SignLogSelectedCutVerified2752

namespace Alias29.U2752.Verifier.Reference.Selected
open ShrincsGolf OracleComp ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.Signer.Scan.PathWire.Selected (Offer TypedAt Tail witness)
open Uniform2752.Digest (Accepted)
open Keygen.RootPackets (Pair)
open Descriptors (profileIndex)
open FirstPlain (bits)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

variable {h : Hash} {m : Message} {pk : PublicKey} {a : Accepted}
    {w : Wire.Sig2752 (profileIndex a)} {s y : MachineState} {r : Nat} {sa : Salt}

/-- Only tails actually stored by this callback need a producer certificate. -/
def Producer (f : Offer s y (profileIndex a) r h sa) (pk : PublicKey) : Prop :=
  ∀ path : Signer.Scan.OwnerCodec.Path (profileIndex a),
    Tail (profileIndex a) r (Signer.Scan.PathWire.observed (profileIndex a) r s) y path →
      ∃ P D, Cuts h a (f.ok.head.attach path) pk P D

theorem selected (f : Offer s y (profileIndex a) r h sa)
    (reply : h (msg sa.val m) = a.val) (prod : Producer (a := a) f pk) :
    ∃ w : Wire.Sig2752 (profileIndex a),
      TypedAt y (profileIndex a) w ∧
      y.getMem 0x70000 = BitVec.ofNat 64 sa.val ∧
      y.getMem 0x70008 = BitVec.ofNat 64 (sa.val / 2^64) ∧
      y.getMem 0x70010 = 0 ∧
      (evalWithAnswerFn h (images2752.run .verify (m,pk,Wire.pack w))).output = some () := by
  obtain ⟨path,typed,sw,salt,tail⟩ := witness f
  obtain ⟨p,d,cuts⟩ := prod path tail
  refine ⟨_,typed,sw.lo,sw.hi,sw.pad,verified cuts ?_⟩
  change h (msg f.ok.head.salt.val m) = a.val
  rw [salt,reply]

#print axioms selected
end Alias29.U2752.Verifier.Reference.Selected
