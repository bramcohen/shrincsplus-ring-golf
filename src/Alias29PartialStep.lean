import Alias29PartialRank
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paths Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 17000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {u : ℕ}
    {key : X → Fin u} {w : Path}
abbrev Amount (H : Type) := (H → Status) → (H → Choice) → ℚ
def afterCost (b : Fin 11) (m : Mask) (V : Amount H) (g : H → Status)
    (r : H → Choice) (z : H → Fin (radix b.val)) :=
  avg (fun t => Masks.ind (matchesMask b.val m r z t)) * V g r
def partialCost (u : ℕ) (w : Path) (b : Fin 11) (d : Fin 4) (incoming : Bool)
    (mark : Marks H) (V : Amount H) (g : H → Status) :=
  ∑ m ∈ missing d, jointSum g u b.val (flipWord w (4*b.val)) (due incoming d m) mark
    (afterCost b m V g) / (radix b.val:ℚ)^Fintype.card H
def Bridge (p : X → Path) (key : X → Fin u) (w : Path) (b : Fin 11)
    (mark : Marks H) (F : (H → Path) → ℚ) (V : Amount H) :=
  ∀ (S : H → Finset X) (M : H → ℚ) (g : H → Status),
    (∀ j, ∀ x ∈ S j, ((p x).site 0).val < u) →
    (∀ j, Paired.History p key w (S j) b.val (M j) (g j)) →
    ∀ (r : H → Choice) (T : H → Finset X) (N : H → ℚ),
      (∀ j, T j ⊆ S j) → (∀ j, (T j).Nonempty) →
      (∀ j, ∀ x ∈ T j, Choice.Matches (p x) w (4*b.val) (r j)) →
      (∀ j, Paired.History p key w (T j) (b.val+1) (N j) ((g j).after b.val (r j) (mark r j))) →
      ∑ x ∈ Fintype.piFinset T, F (p ∘ x) ≤ (∏ j, N j) * V g r
theorem partialStep [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u) (b : Fin 11)
    (d : Fin 4) (incoming : Bool) (mark : Marks H) (ok : safe mark)
    {F : (H → Path) → ℚ} {V : Amount H}
    (lo : ∀ a, 0≤F a) (hi : ∀ g r, 0≤V g r)
    (next : Bridge p key w b mark F V) :
    Advances p key w b.val (charge b d w incoming F) (partialCost u w b d incoming mark V) := by
  intro S M g hp old
  simp only [charge,partialCost]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro m hm
  simp only [avg,←sum_div,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have nz (j) := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (old j))
  refine dutyJoint hu hw hp b.isLt old mark nz ok
    (fun x z => realWord w b.val (due incoming d m) m F (p ∘ x) z) ?_ ?_
    (afterCost b m V g) ?_ ?_
  · intro x z
    rw [realWord];split
    · exact mul_nonneg (nonnegAvg _) (lo _)
    exact le_rfl
  · intro x z e
    exact Classical.byContradiction fun n => e (if_neg n)
  · intro r z;exact mul_nonneg (nonnegAvg _) (hi _ _)
  intro r T N sub ne model h z
  have v := next S M g hp old r T N sub ne model h
  rw [afterCost,mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left v (nonnegAvg _))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  have l (j : H) := model j (x j) (Fintype.mem_piFinset.mp hx j)
  rw [realWord];split
  · simp only [allDigits (p ∘ x) w b.val l]
    exact le_rfl
  exact mul_nonneg (nonnegAvg _) (lo _)
#print axioms partialStep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
