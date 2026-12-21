import Uniform2754IncompleteD1TrimChord
import Uniform2754IncompleteForestCharges
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open Forest
open _root_.Uniform2754.GridCalc (forestPrice)

def Big (x : ℚ) := x = 0 ∨ 1 ≤ x

theorem Big.nn {x : ℚ} (h : Big x) : 0 ≤ x := by
  rcases h with h|h <;> linarith

theorem Big.add {x y : ℚ} (hx : Big x) (hy : Big y) : Big (x+y) := by
  rcases hx with h|h
  · rwa [h,zero_add]
  exact Or.inr (h.trans (le_add_of_nonneg_right hy.nn))

theorem Big.mul {x y : ℚ} (hx : Big x) (hy : Big y) : Big (x*y) := by
  rcases hx with h|h
  · exact Or.inl (by rw [h,zero_mul])
  rcases hy with g|g
  · exact Or.inl (by rw [g,mul_zero])
  exact Or.inr (one_le_mul_of_one_le_of_one_le h g)

theorem bigSum {ι : Type} (s : Finset ι) (f : ι → ℚ) (h : ∀ i, Big (f i)) :
    Big (∑ i ∈ s, f i) := by
  let _ : DecidableEq ι := Classical.typeDecidableEq _
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by rw [sum_empty])
  | @insert x s hx ih =>
    rw [sum_insert hx]
    exact (h x).add ih

theorem bigPrice (j e : ℕ) : Big (forestPrice 8 e j : ℚ) := by
  have h : Large (labelBase j) := by
    cases j with
    | zero => exact Or.inl (by apply NNRat.coe_injective; change (2:ℚ)^0-1 = 0; norm_num)
    | succ j =>
      right
      apply (NNRat.cast_le (K:=ℚ)).mp
      rw [NNRat.cast_one]
      change 1 ≤ (2:ℚ)^(j+1)-1
      rw [pow_succ]
      linarith [one_le_pow₀ (n := j) (by norm_num : (1:ℚ) ≤ 2)]
  unfold forestPrice
  rcases h.pow e with a|a
  · left
    rw [a,gridZero,NNRat.cast_zero]
  right
  simpa using (NNRat.cast_le (K:=ℚ)).mpr (largeGrid (n:=8) (by decide) a)

theorem bigReplay (g : ℤ) (b : ℕ) (gap : ℤ) (w : Spot → ℚ) (hw : ∀ i, Big (w i))
    (c : ℕ) (l y : ℤ) (need : Bool) (r : ℕ) :
    Big (Forest.replay g b gap w c l y need r) := by
  induction c generalizing l y need r with
  | zero =>
    rw [Forest.replay]
    split <;> simp [Big]
  | succ c ih =>
    rw [Forest.replay]
    apply bigSum
    intro z
    cases r with
    | zero => exact ih _ _ _ 0
    | succ r =>
      rw [liftMark]
      exact (ih _ _ _ _).add ((hw _).mul (ih _ _ _ _))

theorem bigNode (L b c r : ℕ) (gap : ℤ) (e : ℕ) : Big (nodeBill L b c r gap e) :=
  bigReplay _ _ _ _ (fun i => bigPrice i.1 e) _ _ _ _ _

#print axioms bigNode
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
