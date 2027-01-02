import ReaderPhysicalBlock2752
import Uniform2752NonceRankFill

/-! ReaderPhysicalRank2752.md. Match the two linked children in physical order. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (widen)
open Physical (packed)


open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Fill quarterFill halfFill)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

variable {p : P} {o : Owner p} {t : Fin 6} {i : Rank p t} {zeros : Zeros p}
  {H ptr : BitVec 64} {s a : MachineState} {child : Bool → Fill} {q : Hash}

theorem physicalHeader (tag : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header p H) :
    H.toNat = 231 + (widen (packed p)).val * 2^8 := by
  unfold _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets.pos at tag
  simp only [widen,packed]
  omega

theorem halfRank (h : t.val < 2) (tag : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header p H)
    (each : ∀ b, QuarterAt zeros (branchCell o h i b) (child b))
    (left : (halfFill s H o.val ⟨t.val,h⟩ ptr).left = (child false).node q 0)
    (right : (halfFill s H o.val ⟨t.val,h⟩ ptr).right = (child true).node q 0) :
    AtRank q zeros o t i (halfFill s H o.val ⟨t.val,h⟩ ptr) := by
  rw [AtRank,dif_pos h]
  refine ⟨⟨physicalHeader tag,?_⟩,rfl,child,each,left,right⟩
  change o.val*2^15 + t.val*2^14 + 256 = 256 + (2*o.val+t.val)*2^14 + 0*2^26
  omega

def quarterAtRank (a : MachineState) (H : BitVec 64) (o : Owner p) (h : 2 ≤ t.val)
    (i : Rank p t) : Fill :=
  quarterFill a H o.val ⟨(t.val-2)/2,by omega⟩ ⟨(t.val-2)%2,by omega⟩ (cell o h i).2

theorem quarterRank (h : 2 ≤ t.val) (tag : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header p H)
    (small : (quarterAtRank a H o h i).right.hi.toNat < 2)
    (left : projectTriple (quarterAtRank a H o h i).left = (zeros (cell o h i).1).1)
    (right : projectTriple (quarterAtRank a H o h i).right = (zeros (cell o h i).1).2) :
    AtRank q zeros o t i (quarterAtRank a H o h i) := by
  rw [AtRank,dif_neg (Nat.not_lt.mpr h)]
  refine ⟨⟨physicalHeader tag,?_⟩,rfl,small,left,right⟩
  change (4*o.val + 2*((t.val-2)/2) + (t.val-2)%2)*2^14 + (2^26 + 256) =
    256 + (4*o.val + (t.val-2))*2^14 + 1*2^26
  omega

#print axioms physicalHeader
#print axioms halfRank
#print axioms quarterRank
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
