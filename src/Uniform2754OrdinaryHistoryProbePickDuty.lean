import Uniform2754OrdinaryHistoryProbePickJoint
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
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 7600
set_option synthInstance.maxHeartbeats 80000

variable {X H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {p : X → Path} {key : X → Fin u} {w : Path}
  {S : H → Finset X} {M : H → ℚ} {g : H → Status} {m : Mask}

theorem fundedDuty [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ j, ∀ x ∈ S j, ((p x).site 0).val < u) (hb : b < 11)
    (old : ∀ j, History p key w (S j) b (M j) (g j))
    (mark : (H → Choice) → H → Bool)
    (nz : ∀ j, 0 ≤ M j)
    (tags : ∀ (r : H → Choice) j, Available (r j).radius ((r j).shape.finalBit-1) (mark r j))
    (F : (H → X) → (H → Fin (radix b)) → ℚ) (hf : ∀ x z, 0 ≤ F x z)
    (supp : ∀ x z, F x z ≠ 0 → Duties w (4*b) m (p ∘ x))
    (V : (H → Choice) → (H → Fin (radix b)) → ℚ) (hv : ∀ r z, 0 ≤ V r z)
    (next : ∀ (r : H → Choice) (T : H → Finset X) (N : H → ℚ),
      (∀ j, T j ⊆ S j) → (∀ j, (T j).Nonempty) →
      (∀ j, ∀ x ∈ T j, Choice.Matches (p x) w (4*b) (r j)) →
      (∀ j, History p key w (T j) (b+1) (N j) ((g j).after b (r j) (mark r j))) →
      (∀ j,N j = M j * cost (g j) u b (mark r j) (r j)) →
      (∀ j,T j = sector p w b (S j) (r j)) →
      ∀ z, ∑ x ∈ Fintype.piFinset T, F x z ≤ (∏ j, N j) * V r z) :
    (∑ x ∈ Fintype.piFinset S, ∑ z, F x z) ≤
    (∏ j, M j) * jointSum g u b (flipWord w (4*b)) m mark V := by
  let G (a : Labeling m H) (x : H → X) (z : H → Fin (radix b)) :=
    if ∀ j, assigned (p (x j)) w (4*b) (role a j) then F x z else 0
  have lo (a x z) : 0 ≤ G a x z := by unfold G;split;exact hf x z;exact le_rfl
  have hi (a x z) : G a x z ≤ F x z := by unfold G;split;exact le_rfl;exact hf x z
  have l (x z) : F x z ≤ ∑ a, G a x z := by
    by_cases eq : F x z=0
    · rw [eq];exact sum_nonneg (fun a _ => lo a x z)
    obtain ⟨a,d⟩ := distribute (supp x z eq)
    refine le_trans ?_ (single_le_sum (f:=fun a => G a x z) (fun a _ => lo a x z) (mem_univ a))
    exact le_of_eq (if_pos d).symm
  refine (sum_le_sum (fun x _ => sum_le_sum (fun z _ => l x z))).trans ?_
  have sw (x) : (∑ z, ∑ a, G a x z) = ∑ a, ∑ z, G a x z := sum_comm
  simp_rw [sw]
  rw [sum_comm,jointSum,mul_sum]
  apply sum_le_sum
  intro a _
  refine fundedJoint hu hw hp hb old mark nz tags (G a) (lo a) ?_ V hv ?_
  · intro x z q;exact of_not_not fun e => q (if_neg e)
  intro r T N h i j k paid sets z
  exact (sum_le_sum (fun x _ => hi a x z)).trans (next r T N h i j k paid sets z)

#print axioms fundedDuty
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
