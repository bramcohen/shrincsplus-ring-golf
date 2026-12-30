import SignLogCapChildMatched2752
import SignLogAppendSite2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Lower (children)
open Uniform2752.GiveUp.LogRows.Orders (nodup_ne_prior)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {s t u : MachineState} {a : BitVec 256} {n m i : Nat} {b : Word}

theorem noPairTwin {xs : List RowLabel} (ok : xs.Nodup) (live : n < xs.length)
    (older : ∀ j (hj : j < n), Record s (HT3.Matched.old s j) (xs[j]'(lt_trans hj live)))
    (current : decoded a = xs[n]) : ∀ j < n, ¬ HT3.Matched.equal s a j := by
  intro j hj same
  have enc := pairLimbs a
  rw [current,← same.1,← same.2] at enc
  exact nodup_ne_prior ok hj live (Encodes.unique (older j hj) enc)

theorem pairClear (out : OwnerMatched.Inserted b i s u a n m) (agree : Agree u t)
    (noneFound : ∀ j < n, ¬ HT3.Matched.equal s a j) (zero : s.getReg .x26 = 0) :
    t.getReg .x26 = 0 ∧ extractWord32 (t.getMem (TopHash.slot s+24)) 1 = 0 := by
  rw [agree.regs .x26 (by decide) (by decide),agree.getMem]
  rcases out.twins with ⟨_,x26,cell⟩ | ⟨j,hj,_,same,_⟩
  · exact ⟨x26.trans zero,cell⟩
  · exact False.elim (noneFound j hj same)

theorem pairOutput (out : OwnerMatched.Inserted b i s u a n m) (agree : Agree u t)
    (left : (s.getReg .x17).toNat < 2^32) (right : (s.getReg .x18).toNat < 2^32) :
    Record t (TopHash.slot s) (decoded a) ∧
      children t (TopHash.slot s) = (s.getReg .x17,s.getReg .x18) ∧
      (extractWord32 (t.getMem (TopHash.slot s+24)) 0).toNat = a.toNat % 2^120 % m := by
  have widen {p : Word} (small : p.toNat < 2^32) : (p.truncate 32).zeroExtend 64 = p := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
      BitVec.toNat_setWidth,Nat.mod_eq_of_lt small]
  refine ⟨?_,?_,?_⟩
  · rw [Record,agree.getMem,agree.getMem,out.record.lo,out.record.hi]
    exact pairLimbs a
  · simp only [children,agree.getMem,out.record.left,out.record.right,widen left,widen right]
  · rw [agree.getMem]
    exact out.record.label

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
