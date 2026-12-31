import Uniform2752LargeDateCaps
import Uniform2754ChainRepairPhysicalPiece
import Alias29ContactsDeepSplit

/-! HeavyLean2752. Use exactClasses directly to avoid importing the
large row proofs behind ChainRepairPhysicalClasses. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open Uniform2754.HighSource Uniform2754.HighSource.Return.OrbitBill
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def outerWeight (k : Fin 3) (q : ℕ) : ℚ :=
  2^20 * 10^6 * (npos k : ℚ) * Load.common k q

theorem late_exact (k : Fin 3) (q j : ℕ) (hj : 36 ≤ j) :
    W k q * prob q (deepAt j k q) = outerWeight k q * ∑ m, Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k q j m := by
  have no (b : Bucket q) (x : Ticket) : ¬ partialAt j (span j) k q b x := by
    intro t
    apply t.2
    rw [span,min_eq_right (by omega : 45-j ≤ 11)]
    exact fullHorizon k b x t.1
  have zero : occurrenceCost (partialAt j (span j)) k q = 0 := by
    simp [occurrenceCost,Masks.ind,no,avgConst]
  have unit : occurrenceCost (deepAt j) k q = Load.unitCap k * prob q (deepAt j k q) := by
    unfold occurrenceCost prob
    exact avg_mul _ _
  have e := exactClasses k q j (span j) (span_le j)
  rw [zero,add_zero] at e
  change occurrenceCost (deepAt j) k q = ∑ m, Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k q j m at e
  rw [← e,unit]
  unfold W weightW outerWeight
  simp only [mul_assoc]

theorem live_grid (k : Fin 3) (i : ℕ) :
    (i ∈ range 98 ∧ live k i ∧ i+1 < 46) ↔ i ∈ Ico 28 45 := by
  have cut : ∀ t : Fin 3, 46 ≤ edgeCut t := by decide +kernel
  have := cut k
  rw [mem_Ico,mem_range]
  unfold live
  omega

theorem final_iff :
    (∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      ∀ j ∈ Ico 36 44, W k (i+1) * prob (i+1) (deepAt j k (i+1)) ≤ dateCap k (i+1) j) ↔
    (∀ k : Fin 3, ∀ u : Fin 17, ∀ t : Fin 8,
      outerWeight k (u.val+29) * (∑ m, Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k (u.val+29) (t.val+36) m) ≤
        dateCap k (u.val+29) (t.val+36)) := by
  constructor
  · intro h k u t
    obtain ⟨hi,hl,hq⟩ := (live_grid k (u.val+28)).mpr (mem_Ico.mpr ⟨by omega,by omega⟩)
    rw [← late_exact k (u.val+29) (t.val+36) (by omega)]
    exact h k _ hi hl hq _ (mem_Ico.mpr ⟨by omega,by omega⟩)
  · intro h k i hi hl hq j hj
    have ha := mem_Ico.mp ((live_grid k i).mp ⟨hi,hl,hq⟩)
    have hb := mem_Ico.mp hj
    rw [late_exact _ _ _ hb.1]
    have e := h k ⟨i-28,by omega⟩ ⟨j-36,by omega⟩
    simpa only [show i-28+29 = i+1 by omega, Nat.sub_add_cancel hb.1] using e

#print axioms late_exact
#print axioms live_grid
#print axioms final_iff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort
