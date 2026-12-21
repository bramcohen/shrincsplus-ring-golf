import Uniform2754OrderedAligned
import Alias29PinSchedule
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Ordered
open Contacts Paired Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {X H : Type} [Fintype H] [DecidableEq H] {p : X → Path} {T : H → Finset X}
  {M : H → ℚ} {b u i m : ℕ} {key : X → Fin u} {w : Path} {g : H → Status}

def rowFee (u b i m : ℕ) (g : Status) (j : ℕ) (l : List Pin) (owner : Prop) : ℚ :=
  if owner then alignedFee (i+1) m g * factor (i+1+j) l else schedule u b g l

theorem alignedBox (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ a, Paired.History p key w (T a) b (M a) (g a))
    (date : 4*b = i+1) (late : 27 ≤ i+1) (short : m ≤ 10)
    (A : Finset H) (j : H → ℕ) (x : H → ℤ) (l : H → List Pin)
    (legal : ∀ a ∈ A, j a+2 ≤ m) (finish : ∀ a ∈ A, i+1+j a ≤ 44)
    (ok : ∀ a, valid (if a ∈ A then i+1+j a else 0) (l a))
    (E : Finset (H → X))
    (inside : ∀ y ∈ E, ∀ a, y a ∈ T a)
    (marks : ∀ y ∈ E, ∀ a ∈ A, markAt (p (y a)) w i (j a) (x a))
    (later : ∀ y ∈ E, ∀ a, visits (p (y a)) (l a)) :
    (E.card:ℚ) ≤ (∏ a, M a) * ∏ a, rowFee u b i m (g a) (j a) (l a) (a ∈ A) := by
  let U := fun a => (T a).filter fun z =>
    (a ∈ A → markAt (p z) w i (j a) (x a)) ∧ visits (p z) (l a)
  have sub : E ⊆ Fintype.piFinset U := fun y hy => Fintype.mem_piFinset.mpr fun a =>
    mem_filter.mpr ⟨inside y hy a,marks y hy a,later y hy a⟩
  refine (Nat.cast_le.mpr (card_le_card sub)).trans ?_
  rw [Fintype.card_piFinset,Nat.cast_prod,←prod_mul_distrib]
  apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
  intro a _
  have h := ok a
  have v : ∀ z ∈ U a, visits (p z) (l a) := fun z hz => (mem_filter.mp hz).2.2
  by_cases ha : a ∈ A
  · rw [if_pos ha] at h
    rw [rowFee,if_pos ha,←mul_assoc]
    exact aligned_chain hu hw (old a) (filter_subset _ _) date late (finish a ha)
      (legal a ha) short (x:=x a) (fun z hz => (mem_filter.mp hz).2.1 ha) _ h v
  rw [if_neg ha] at h
  rw [rowFee,if_neg ha]
  exact scheduled hu hw (old a) (filter_subset _ _) _ h v

#print axioms alignedBox
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Ordered
