import Uniform2752NonceMixedPackets
import Uniform2752NonceMixedQuarter
import Uniform2752NonceMixedData
import SignLogA5QuarterTurn2752

/-! The two arm reads can have different capture degrees. See NonceMixedRoot2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf RiscvZkvm.Rv64
open Short2755.Primary.RootGame.FitsCert (P)
open _root_.Alias29.U2752.Signer.Scan.Attached.Route (height)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (LocalSeek MixedData Paid OrdinaryRows)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Fill quarterFill quarterSlot)
open _root_.Alias29.U2752.Signer.MenuChain (spec load)
open _root_.Alias29.U2752.Signer.MenuMiss (serial degree row)
open MenuRisk (Width)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

variable {p : P} {t : Fin 6} {a b s v u w : MachineState} {H : BitVec 64}

theorem childFill_eq (a : MachineState) (H : BitVec 64) (o : Owner p)
    (ht : t.val < 2) (i : Rank p t) (j : Bool) (n : Fin 5)
    (eq : n.val = Width.coord i.val j) :
    childFill a H o ht i j =
      quarterFill a H o.val ⟨t.val,ht⟩ ⟨j.toNat,by cases j <;> decide⟩ n := by
  have first : (⟨((Width.child t ht j).val-2)/2,by omega⟩ : Fin 2) = ⟨t.val,ht⟩ := by
    apply Fin.ext
    cases j <;> simp only [Width.child,Bool.toNat_false,Bool.toNat_true] <;> omega
  have second : (⟨((Width.child t ht j).val-2)%2,by omega⟩ : Fin 2) =
      ⟨j.toNat,by cases j <;> decide⟩ := by
    apply Fin.ext
    cases j <;> simp only [Width.child,Bool.toNat_false,Bool.toNat_true] <;> omega
  unfold childFill quarterAtRank
  rw [first,second]
  exact congrArg (quarterFill a H o.val ⟨t.val,ht⟩ ⟨j.toNat,by cases j <;> decide⟩)
    (show (branchCell o ht i j).2 = n from Fin.ext eq.symm)

theorem mixedArm {x : Paid} {y : ℕ} {g : Hash}
    (rows : OrdinaryRows x a) (r : LocalSeek x.p y b) (tag : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header x.p H)
    (same : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h =
      vectorAt x.p (Ordered.canonical x.p) g)
    (data : MixedData (height x.p) a b s v) (o : Owner x.p)
    (ht : t.val < 2) (i : Rank x.p t) (j : Bool) (n : Fin 5)
    (eq : n.val = Width.coord i.val j)
    (l : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.QuarterPath.Arm o.val t.val i.val j.toNat n.val H s u)
    (m : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.QuarterPath.Arm o.val t.val i.val j.toNat n.val H v w) :
    (spec g w H (serial o.val t.val j.toNat) (degree v 1) n.val).1 =
    (spec x.h u H (serial o.val t.val j.toNat) (degree s 1) n.val).1 ∧
    InsertCalls (p := x.p) g
      (quarterSlot (d := height x.p) ⟨o.val,by rw [← snapshotSize]; exact o.isLt⟩
        ⟨t.val,ht⟩ ⟨j.toNat,by cases j <;> decide⟩ n)
      (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.requests g w H (serial o.val t.val j.toNat) n.val) := by
  have bound : o.val < (height x.p).count := (snapshotSize x.p) ▸ o.isLt
  have ho : o.val < 64 := bound.trans_le (by cases height x.p <;> decide)
  have d := data.move (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.QuarterPath.copy l.hold.mem ho) (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.QuarterPath.copy m.hold.mem ho)
  obtain ⟨ll,lr,ml,mr⟩ := d.loads bound ht (show j.toNat < 2 by cases j <;> decide)
  have root : (childFill a H o ht i j).node x.h 0 = (childFill b H o ht i j).node g 0 :=
    mixedQuarter rows r tag same o (t := Width.child t ht j)
      (by simp only [Width.child]; omega) (branchIndex ht i j)
  rw [childFill_eq a H o ht i j n eq,childFill_eq b H o ht i j n eq] at root
  change load u (row o.val t.val j.toNat + _root_.Alias29.U2752.Signer.MenuMiss.w 32) = _ at lr
  change load w (row o.val t.val j.toNat + _root_.Alias29.U2752.Signer.MenuMiss.w 32) = _ at mr
  constructor
  · simp only [spec,l.left,l.right,m.left,m.right,ll,lr,ml,mr]
    rw [← Fill.walk_zero,← Fill.walk_zero]
    exact root.symm
  have hi : 2 ≤ (Width.child t ht j).val := by simp only [Width.child]; omega
  have site : AtRank g (Ordered.canonical x.p) o (Width.child t ht j)
      (branchIndex ht i j) (childFill b H o ht i j) :=
    syntheticQuarter r tag g o hi (branchIndex ht i j)
  rw [childFill_eq b H o ht i j n eq] at site
  let ref := Ordered.endpoint x.p b b
  refine insertCalls (s := w) site (z := quarterSlot (ref.owner o) ⟨t.val,ht⟩
    ⟨j.toNat,by cases j <;> decide⟩ n) ?_ ?_ ?_
  · refine ⟨ref.owner o,rfl,?_⟩
    rw [dif_neg (Nat.not_lt.mpr hi)]
    exact (ref.childSlot o ht i j n eq).symm
  · rw [m.left]
    exact ml
  · rw [m.right]
    exact mr

#print axioms childFill_eq
#print axioms mixedArm
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
