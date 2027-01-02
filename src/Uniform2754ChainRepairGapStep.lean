import Alias29ContactsPairCutCombine
import Uniform2754ChainRepairGapPackage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open _root_.Alias29.CDF
set_option synthInstance.maxHeartbeats 80000
variable {X H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {p : X → Path} {key : X → Fin u} {w : Path}
  {S : H → Finset X} {M : H → ℚ} {g : H → Status} {m : Mask} {l : H → Role}
theorem exactJoint [DecidableEq X]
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
      (∀ j,N j=M j*cost (g j) u b (mark r j) (r j)) →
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
    exact next r T _ sub ne m a (fun _ => rfl) z
  have e : Fintype.piFinset (family i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact ne (fun j => ⟨x j,Fintype.mem_piFinset.mp hx j⟩)
  rw [e,sum_empty]
  exact mul_nonneg (prod_nonneg fun j _ => mul_nonneg
    (nz j) (costPos ..)) (hv _ _)


theorem exactDuty [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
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
      (∀ j,N j=M j*cost (g j) u b (mark r j) (r j)) →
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
  refine exactJoint hu hw hp hb old mark nz tags (G a) (lo a) ?_ V hv ?_
  · intro x z q;exact of_not_not fun e => q (if_neg e)
  intro r T N h i j k e z
  exact (sum_le_sum (fun x _ => hi a x z)).trans (next r T N h i j k e z)
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {X H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {p : X → Path} {key : X → Fin u} {w : Path}
def Carries (p : X → Path) (key : X → Fin u) (w : Path) (b : ℕ)
    (f : (H → Path) → ℚ) (F : (H → Status) → ℚ) : Prop :=
  ∀ (S A : H → Finset X) (M : H → ℚ) (g : H → Status),
    (∀ j,Package p key w (S j) (A j) b (M j) (g j)) →
    (∑ x ∈ Fintype.piFinset S, f (p ∘ x)) ≤ (∏ j,M j)*F g

theorem carryStep [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u) (hb : b<11)
    (d m : Mask) (mark : Marks H) (ok : safe mark)
    {f : (H → Path) → ℚ} {F : (H → Status) → ℚ}
    (lo : ∀ a, 0≤f a) (hi : ∀ a, 0≤F a)
    (next : Carries p key w (b+1) f F) :
    Carries p key w b (fun a => avg (realWord w b m d f a))
      (fun g => jointSum g u b (flipWord w (4*b)) m mark (quoteWord b d F g mark) /
        (radix b:ℚ)^Fintype.card H) := by
  intro S A M g old
  have hp (j) (x) (hx : x∈S j) := (old j).width x ((old j).carry.1 hx)
  have h (j) := (old j).carry.exact
  simp only [avg,←sum_div,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have nz (j) := (Nat.cast_nonneg _).trans (totalHistory hu hw (h j))
  refine exactDuty hu hw hp hb h mark nz ok
    (fun x z => realWord w b m d f (p ∘ x) z) ?_ ?_ (quoteWord b d F g mark) ?_ ?_
  · intro x z
    rw [realWord];split
    · exact mul_nonneg (nonnegAvg _) (lo _)
    exact le_rfl
  · intro x z e
    exact Classical.byContradiction fun n => e (if_neg n)
  · intro r z;exact mul_nonneg (nonnegAvg _) (hi _)
  intro r T N sub ne model _ rate z
  let c := avg (fun t => Masks.ind (matchesMask b d r z t))
  have v := next T (fun j => extend p w (A j) b (r j)) N (afterwards b g mark r)
    (fun j => by rw [rate j];exact (old j).progress hu hw hb (sub j) (ne j) (model j) _ (ok r j))
  rw [quoteWord,mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left v (nonnegAvg _))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  have l (j : H) := model j (x j) (Fintype.mem_piFinset.mp hx j)
  rw [realWord];split
  · simp only [allDigits (p ∘ x) w b l]
    exact le_rfl
  exact mul_nonneg (nonnegAvg _) (lo _)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
