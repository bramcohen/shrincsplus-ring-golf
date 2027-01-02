import Uniform2754LateIncompleteDirect
import Uniform2754LateProductData
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Finset PooledRows Ordered.Census
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
section
def DayPrice (j : Fin 44) (A : ℚ) : Prop :=
  0 ≤ A ∧ ∃ M : Cell → ℕ → ℚ,
    (∀ c ∈ upperCells, DirectOpen c j.val (M c)) ∧
    ∀ d ≤ 28, fullEnvelope j.val M d * 134^d ≤ A

theorem DayPrice.bound {j : Fin 44} {A : ℚ} (h : DayPrice j A)
    (lo : 32 ≤ j.val) (hi : j.val < 34) :
    (∑ x ∈ upperCells, incomplete j x.1 x.2) ≤ A * SideBudget.limit := by
  obtain ⟨nn,M,paid,upper⟩ := h
  refine (openSum j lo hi).trans ?_
  refine le_trans ?_ (SideBudget.collapse A nn Sides.cost Sides.cost_eq)
  exact sum_le_sum (directGap j.val M paid A nn upper)

theorem incomplete_of_days {A B ticks : ℚ}
    (a : DayPrice 32 A) (b : DayPrice 33 B)
    (budget : (A+B) * SideBudget.limit ≤ ticks) :
    pooled incomplete ≤ ticks := by
  rw [incompleteUpper]
  rw [add_mul] at budget
  exact (add_le_add (a.bound (by decide) (by decide))
    (b.bound (by decide) (by decide))).trans budget

#print axioms incomplete_of_days
end

def degreePrice (n u c d : ℕ) : ℚ :=
  (((_root_.Uniform2754.LateProduct.price n u c : ℚ) + 1) / 2^192) / ((_root_.Uniform2754.LateProduct.V n u c d : ℚ) / 65536)

def amount (c : ℕ) (x : Cell) (d : ℕ) : ℚ :=
  Load.unitCap x.1 * degreePrice (x.2.val+1) (Event.width x.1) c d

private theorem factorsPositive : ∀ k : Fin 3, ∀ c : Fin 2, ∀ i : Fin 28,
    7 ≤ i.val+1 → ∀ d : Fin 29, d.val ≤ i.val+1 →
      0 < _root_.Uniform2754.LateProduct.V (i.val+1) (Event.width k) c.val d.val := by
  decide +kernel

theorem factorPositive (k : Fin 3) {c n d : ℕ} (hc : c < 2)
    (lo : 7 ≤ n) (hi : n ≤ 28) (hd : d ≤ n) :
    0 < _root_.Uniform2754.LateProduct.V n (Event.width k) c d := by
  obtain _ | n := n
  · omega
  exact factorsPositive k ⟨c,hc⟩ ⟨n,by omega⟩ lo ⟨d,by omega⟩ hd

#print axioms factorPositive
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
