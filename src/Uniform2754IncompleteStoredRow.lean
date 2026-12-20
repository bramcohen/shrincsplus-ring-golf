import Uniform2754IncompleteStored
import Uniform2754IncompleteAssembly

namespace Uniform2754.IncompleteRows.Stored
open Finset
noncomputable section
variable {t : ℕ} {A : Row t}

structure Tables (A : Row t) where
  waves : Waves
  ends : Ends A.roots A.rho
  mono : ∀ n, Monotone (A.roots.up n)

namespace Tables
variable (T : Tables A)

def dot (q : ℕ) (v : Term t) :=
  ∑ r ∈ range (q+1), storedRate T.waves T.ends A.windows q t r v.route * v.marks r

theorem dotBound {q : ℕ} (hi : q ≤ 28) (v : Term t) : A.dot q v ≤ T.dot q v := by
  apply sum_le_sum
  intro r hr
  exact mul_le_mul_of_nonneg_right (rateBound T.waves T.ends A.windows T.mono v.allowed q r
    (by have := mem_range.mp hr; omega)) (by positivity)

def atLength (q L : ℕ) : ℚ≥0 :=
  if A.explicitForest L then
    ∑ c ∈ range (q+1), (A.primary L c).mass A.moment q c *
      ((A.forest L c).map (T.dot q)).sum
  else premium A.moment q 0 (A.tiltPrice L) * A.area L * T.dot q (A.tilt L)

private theorem mapSum {α : Type} (f g : α → ℚ≥0) (le : ∀ v, f v ≤ g v) (l : List α) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (le v) ih

theorem lengthBound {q : ℕ} (hi : q ≤ 28) (L : ℕ) :
    A.atLength q L ≤ T.atLength q L := by
  rw [Row.atLength,atLength]
  split
  · apply sum_le_sum
    intro c _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mapSum _ _ (T.dotBound hi) _
  exact mul_le_mul_of_nonneg_left (T.dotBound hi _) (by positivity)

end Tables
end
end Uniform2754.IncompleteRows.Stored

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch _root_.Uniform2754.IncompleteRows.Stored
open scoped Classical
noncomputable section

/-- Only served rows need a table certificate. -/
abbrev Data (D : GapData) :=
  ∀ (j : Fin 44) (k : Fin 3) (i : Fin 28), inRange j ∧ 4 ≤ i.val+1 → Tables (D j k i)

variable {D : GapData} (T : Data D)

def storedQuote : Quote := fun j k i =>
  if h : inRange j ∧ 4 ≤ i.val+1 then
    Load.unitCap k * ((2 * ∑ s ∈ range (gapLimit (i.val+1) (j.val+1+11)),
      (T j k i h).atLength (i.val+1) (s+1) : ℚ≥0) : ℚ)
  else 0

theorem storedTotal :
    totalCost (incompleteQuote D) ≤ totalCost (storedQuote T) := by
  unfold totalCost
  rw [← arrange, ← arrange]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro j _
  apply tableMono
  intro k i
  unfold served
  split
  · rename_i h
    rw [incompleteQuote,storedQuote,dif_pos h]
    apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
    apply NNRat.cast_le.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sum_le_sum fun s _ => (T j k i h).lengthBound (by omega) _
  exact le_rfl

theorem storedBudget (paid : Paid D) {limit : ℚ}
    (total : totalCost (storedQuote T) ≤ limit) :
    totalCost gapRows ≤ limit :=
  budget paid ((storedTotal T).trans total)

#print axioms storedBudget
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
