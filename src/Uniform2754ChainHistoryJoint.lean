import Uniform2754ChainHistoryTransfer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

variable {X H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {p : X → Path} {key : X → Fin u} {w : Path}
  {S : H → Finset X} {M : H → ℚ} {g : H → Status}

theorem jointBound [DecidableEq X]
    (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ j, ∀ x ∈ S j, ((p x).site 0).val < u) (hb : b < 11)
    (old : ∀ j, History p key w (S j) b (M j) (g j))
    (og : ∀ j, ordinary (g j))
    (nz : ∀ j, 0 ≤ M j)
    (F : (H → X) → (H → Fin (radix b)) → ℚ) (hf : ∀ x z, 0 ≤ F x z)
    (V : (H → Choice) → (H → Fin (radix b)) → ℚ) (hv : ∀ r z, 0 ≤ V r z)
    (next : ∀ (r : H → Choice) (T : H → Finset X) (N : H → ℚ),
      (∀ j, T j ⊆ S j) → (∀ j, (T j).Nonempty) →
      (∀ j, ∀ x ∈ T j, Choice.Matches (p x) w (4*b) (r j)) →
      (∀ j, ordinary ((g j).after b (r j) true)) →
      (∀ j, History p key w (T j) (b+1) (N j) ((g j).after b (r j) true)) →
      ∀ z, ∑ x ∈ Fintype.piFinset T, F x z ≤ (∏ j, N j) * V r z) :
    (∑ x ∈ Fintype.piFinset S, ∑ z, F x z) ≤
    (∏ j, M j) * ∑ i : Choices g u b (flipWord w (4*b)) (fun _ => none), ∑ z, let r := picked i
      (∏ j, price (g j) u b (r j)) * V r z := by
  let family (i : Choices g u b (flipWord w (4*b)) (fun _ => none)) (j : H) := sector p w b (S j) (picked i j)
  have splitAll : ∀ x ∈ Fintype.piFinset S, ∃ i, x ∈ Fintype.piFinset (family i) := by
    intro x hx
    have e := Fintype.mem_piFinset.mp hx
    choose i hi using fun j => cover hu hw (hp j) hb (old j) (x j) (e j) (l:=none) trivial
    exact ⟨i,Fintype.mem_piFinset.mpr hi⟩
  rw [mul_sum]
  refine (splitSum _ _ splitAll _ (fun x => sum_nonneg (fun z _ => hf x z))).trans ?_
  apply sum_le_sum
  intro i _
  let r := picked i
  let T := family i
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro z _
  rw [←mul_assoc,←prod_mul_distrib]
  by_cases ne : ∀ j, (T j).Nonempty
  · have m : ∀ j, ∀ x ∈ T j, Choice.Matches (p x) w (4*b) (r j) :=
      fun _ _ hx => (mem_filter.mp hx).2
    have sub : ∀ j, T j ⊆ S j := fun _ => filter_subset ..
    have a := fun j => update hu hw (hp j) hb (old j) (og j) (sub j) (ne j) (m j)
    have q : ∀ j, ordinary ((g j).after b (r j) true) := by
      intro j
      have y : r j ∈ offers (g j) u b (flipWord w (4*b)) none := List.get_mem _ _
      rw [offers] at y
      obtain ⟨d,_,e⟩ := List.mem_map.mp y
      rw [←e]
      exact preserve (og j) b d
    exact next r T _ sub ne m q a z
  have e : Fintype.piFinset (family i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact ne (fun j => ⟨x j,Fintype.mem_piFinset.mp hx j⟩)
  rw [e,sum_empty]
  exact mul_nonneg (prod_nonneg fun j _ => mul_nonneg
    (nz j) (pricePos ..)) (hv _ _)

#print axioms jointBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory
