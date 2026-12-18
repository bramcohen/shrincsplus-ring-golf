import Uniform2754OrdinaryHistoryProbePickTicket
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

variable {X H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {p : X → Path} {key : X → Fin u} {w : Path}
  {S : H → Finset X} {M : H → ℚ} {g : H → Status}

variable {f : Fin 4 → Bool} {l : H → Role}

theorem fundedJoint [DecidableEq X]
    (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ j, ∀ x ∈ S j, ((p x).site 0).val < u) (hb : b < 11)
    (old : ∀ j, History p key w (S j) b (M j) (g j))
    (mark : (H → Choice) → H → Bool)
    (nz : ∀ j, 0 ≤ M j)
    (tags : ∀ (r : H → Choice) j, Available (r j).radius ((r j).shape.finalBit-1) (mark r j))
    (F : (H → X) → (H → Fin (radix b)) → ℚ) (hf : ∀ x z, 0 ≤ F x z)
    (supp : ∀ x z, F x z ≠ 0 → ∀ j, assigned (p (x j)) w (4*b) (l j))
    (V : (H → Choice) → (H → Fin (radix b)) → ℚ) (hv : ∀ r z, 0 ≤ V r z)
    (next : ∀ (r : H → Choice) (T : H → Finset X) (N : H → ℚ),
      (∀ j, T j ⊆ S j) → (∀ j, (T j).Nonempty) →
      (∀ j, ∀ x ∈ T j, Choice.Matches (p x) w (4*b) (r j)) →
      (∀ j, History p key w (T j) (b+1) (N j) ((g j).after b (r j) (mark r j))) →
      (∀ j,N j = M j * cost (g j) u b (mark r j) (r j)) →
      (∀ j,T j = sector p w b (S j) (r j)) →
      ∀ z, ∑ x ∈ Fintype.piFinset T, F x z ≤ (∏ j, N j) * V r z) :
    (∑ x ∈ Fintype.piFinset S, ∑ z, F x z) ≤
    (∏ j, M j) * ∑ i : Choices g u b (flipWord w (4*b)) l, ∑ z, let r := picked i
      (∏ j, cost (g j) u b (mark r j) (r j)) * V r z := by
  let family (i : Choices g u b (flipWord w (4*b)) l) (j : H) := sector p w b (S j) (picked i j)
  let ok (x : H → X) := ∀ j, assigned (p (x j)) w (4*b) (l j)
  have zero : ∀ x ∈ Fintype.piFinset S, ¬ok x → ∑ z, F x z = 0 := by
    intro x _ n
    exact sum_eq_zero (fun z _ => Classical.byContradiction fun m => n (supp x z m))
  have z0 : (∑ x ∈ (Fintype.piFinset S).filter ok, ∑ z, F x z) =
      ∑ x ∈ Fintype.piFinset S, ∑ z, F x z :=
    sum_subset (filter_subset ..) (fun x hx h => zero x hx (fun m => h (mem_filter.mpr ⟨hx,m⟩)))
  rw [←z0]
  have splitAll : ∀ x ∈ (Fintype.piFinset S).filter ok, ∃ i, x ∈ Fintype.piFinset (family i) := by
    intro x hx
    obtain ⟨a,k⟩ := mem_filter.mp hx
    have e := Fintype.mem_piFinset.mp a
    choose i hi using fun j => cover hu hw (hp j) hb (old j) (x j) (e j) (k j)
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
    have a := fun j => (advance hu hw (hp j) hb (old j) (sub j) (ne j) (m j) (mark r j) (tags r j)).2
    exact next r T _ sub ne m a (fun _ => rfl) (fun _ => rfl) z
  have e : Fintype.piFinset (family i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact ne (fun j => ⟨x j,Fintype.mem_piFinset.mp hx j⟩)
  rw [e,sum_empty]
  exact mul_nonneg (prod_nonneg fun j _ => mul_nonneg
    (nz j) (costPos ..)) (hv _ _)

#print axioms fundedJoint
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
