import Alias29ContactsLaw
import Alias29ContactsFill
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

variable {X H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {p : X → Path} {key : X → Fin u} {w : Path}
  {S : H → Finset X} {M : H → ℚ} {g : H → Stage}

abbrev Choices (g : H → Stage) (u b : ℕ) := (j : H) → Fin (menu (g j) u b).length
def picked (i : Choices g u b) (j : H) := (menu (g j) u b).get (i j)

theorem joint [DecidableEq X]
    (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ j, ∀ x ∈ S j, ((p x).site 0).val < u) (hb : b < 11)
    (old : ∀ j, History p key w (S j) b (M j) (g j))
    (mark : (H → Run) → H → Bool)
    (f : (H → X) → (H → Fin (radix b)) → ℚ) (hf : ∀ x z, 0 ≤ f x z)
    (V : (H → Run) → (H → Fin (radix b)) → ℚ) (hv : ∀ r z, 0 ≤ V r z)
    (next : ∀ (r : H → Run) (T : H → Finset X) (N : H → ℚ),
      (∀ j, T j ⊆ S j) → (∀ j, (T j).Nonempty) →
      (∀ j, ∀ x ∈ T j, Models (p x) w (4*b) (r j)) →
      (∀ j, History p key w (T j) (b+1) (N j) ((g j).after b (r j) (mark r j))) →
      ∀ z, ∑ x ∈ Fintype.piFinset T, f x z ≤ (∏ j, N j) * V r z) :
    (∑ x ∈ Fintype.piFinset S, ∑ z, f x z) ≤
    (∏ j, M j) * ∑ i : Choices g u b, ∑ z, let r := picked i
      (∏ j, cost (g j) u b (mark r j) (r j)) * V r z := by
  let family (i : Choices g u b) (j : H) := sector p w b (S j) (picked i j)
  have cover : ∀ x ∈ Fintype.piFinset S, ∃ i, x ∈ Fintype.piFinset (family i) := by
    intro x hx
    have e := Fintype.mem_piFinset.mp hx
    choose i hi using fun j => menuCover hu hw (hp j) hb (old j) (x j) (e j)
    exact ⟨i,Fintype.mem_piFinset.mpr hi⟩
  rw [mul_sum]
  refine (splitSum _ _ cover _ (fun x => sum_nonneg (fun z _ => hf x z))).trans ?_
  apply sum_le_sum
  intro i _
  let r := picked i
  let T := family i
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro z _
  rw [←mul_assoc,←prod_mul_distrib]
  by_cases ne : ∀ j, (T j).Nonempty
  · have m : ∀ j, ∀ x ∈ T j, Models (p x) w (4*b) (r j) :=
      fun _ _ hx => (mem_filter.mp hx).2
    have sub : ∀ j, T j ⊆ S j := fun _ => filter_subset ..
    have a := fun j => (advance hu hw (hp j) hb (old j) (sub j) (ne j) (m j) (mark r j)).2
    exact next r T _ sub ne m a z
  have e : Fintype.piFinset (family i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact ne (fun j => ⟨x j,Fintype.mem_piFinset.mp hx j⟩)
  rw [e,sum_empty]
  exact mul_nonneg (prod_nonneg fun j _ => mul_nonneg
    ((Nat.cast_nonneg _).trans (totalHistory hu hw (old j))) (costPos ..)) (hv _ _)

omit [Fintype H] [DecidableEq H] in
theorem inactive {j : H} {x : X} (old : History p key w (S j) b (M j) (g j))
    (hx : x ∈ S j) : (p x).site (4*b) = w.site (4*b) ↔ (g j).live = true :=
  old.1 x hx

def centers (g : H → Stage) := univ.filter (fun j => (g j).live=true)

omit [DecidableEq H] in
theorem emptyIff (old : ∀ j, History p key w (S j) b (M j) (g j))
    (x : H → X) (hx : ∀ j, x j ∈ S j) :
    (centers g).card=0 ↔ ∀ j, (p (x j)).site (4*b) ≠ w.site (4*b) := by
  simp only [centers,card_eq_zero,eq_empty_iff_forall_notMem,mem_filter,mem_univ,true_and]
  exact forall_congr' fun j => not_congr (old j |>.1 _ (hx j)).symm

#print axioms joint
#print axioms emptyIff
end
end Short2755.Primary.RootGame.Alias29.Reentry
