import Uniform2754OrderedStartOverflowTotals
import Uniform2754OrderedStartRoster
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset Contacts Batch OrderedViews
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option Elab.async false

namespace Start.Pooled


open _root_.Uniform2754.PriceBridge.Deep.Start.Ordered
open _root_.Alias29.Digest (Ticket)

/-- Only physical events with at most 28 qualifiers at the specified
boundaries. This still includes prefix mass omitted by a sparse replay. -/
def kept (k : Fin 3) (n : ℕ) (z : ℕ × Fin 9) :=
  Load.unitCap k * avg (fun y => probability (fun b : Bucket n =>
    physicalEvent k z.1 z.2 y b ∧ ¬ overflow k boundaries y b))

def actual : ℚ := ∑ k, ∑ n ∈ loads, ∑ z ∈ cells k n,
  commonPrice k n * piece k n z.1 z.2

def ordinary : ℚ := ∑ k, ∑ n ∈ loads, ∑ z ∈ cells k n, commonPrice k n * kept k n z

theorem split (k : Fin 3) (n : ℕ) (z : ℕ × Fin 9) :
    piece k n z.1 z.2 = kept k n z + clipCost k n z.1 z.2 boundaries := by
  have e : excluded k n boundaries (fun _ _ => False) = fun y b => overflow k boundaries y b := by
    funext y b
    simp only [excluded,or_false]
  rw [splitPiece k n z.1 z.2 boundaries (fun _ _ => False),OrderedViews.debit,e]
  rfl

theorem pooled (last : ∀ k, ∀ n ∈ loads, Terminal12 k n) :
    actual ≤ ordinary + 119 / 2^20 := by
  unfold actual ordinary
  have eq (k : Fin 3) (n : ℕ) (z : ℕ × Fin 9) :
      commonPrice k n * piece k n z.1 z.2 = commonPrice k n * kept k n z +
        commonPrice k n * clipCost k n z.1 z.2 boundaries := by
    rw [split k n z,mul_add]
  simp_rw [eq,sum_add_distrib]
  exact add_le_add le_rfl (overflowBound cells last)

theorem allocationEq :
    (∑ k, ∑ n ∈ loads, ∑ z ∈ cells k n,
      (_root_.Uniform2754.PriceBridge.Deep.Start.ticks k n z.1 z.2 : ℚ) / 2^20) =
      376943650 / 2^20 := by
  simp only [←sum_div,←Nat.cast_sum]
  exact congrArg (fun a : ℚ => a / 2^20)
    ((congrArg (fun a : ℕ => (a : ℚ)) _root_.Uniform2754.PriceBridge.Deep.Start.Ordered.allocation).trans (by norm_num))

#print axioms pooled
#print axioms allocationEq
end Start.Pooled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
