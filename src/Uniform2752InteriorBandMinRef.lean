import Uniform2752InteriorBandRefStep
import Uniform2752InteriorBandPathCount

/-! The kernel's minimal table pays every physical minimal set.
The proof needs only the forward simulation of the arc choices. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveRef (NA stepKey minList minimal)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem dominates (l p : ℕ) (z : Bool) (n : ℕ) (bound : l ≤ NA) (f : Test) :
    Profile.tally (state l p z) (lastAge l) n (f ∘ key) ≤ score l p z f := by
  induction n generalizing l p z f with
  | zero =>
    rw [Profile.tally,paths,Finset.sum_singleton,Profile.readKey,Function.comp_apply,
      base,unfold_score]
    exact Nat.le_add_right _ _
  | succ n ih =>
    rw [Profile.recurrence,Function.comp_apply,base,unfold_score]
    apply Nat.add_le_add_left
    let A := choices (state l p z)
    have sub : A ⊆ arcs := filter_subset _ _
    have into : A.image index ⊆ range NA := by
      rintro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (lt (sub hx))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg into (fun _ _ _ => Nat.zero_le _))
    rw [sum_image (inject.mono sub)]
    refine sum_le_sum fun x hx => ?_
    have ax := sub hx
    rw [child,if_pos (accepted bound (mem_filter.mp hx).2),next ax,← age_next ax]
    have eq : (f ∘ key) ∘ Profile.push ((state l p z).right-1) x =
        (f ∘ stepKey l (index x)) ∘ key := by
      funext v
      simp only [Function.comp_apply,step ax]
    rw [eq]
    exact ih _ _ _ (lt ax) _

private theorem score_count (v : Profile.Key) :
    score 0 0 false (fun t => if t = key v then 1 else 0) =
      minimal v.m v.g v.a v.z v.e := by
  unfold score minimal
  change _ = (minList 0 0 false).count (key v)
  generalize minList 0 0 false = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases eq : x = key v <;> simp [eq,ih,add_comm]

theorem physical_count (A : Finset (Finset Arc)) (valid : ∀ S ∈ A, Profile.Valid S)
    (v : Profile.Key) :
    (A.filter fun S => Profile.profile S = v).card ≤ minimal v.m v.g v.a v.z v.e := by
  rw [← score_count v]
  have e : (fun t => if t = key v then 1 else 0 : Test) ∘ key =
      fun u => if u = v then 1 else 0 := by
    funext u
    have inj : Function.Injective key := by
      rintro ⟨a,b,c,d,g⟩ ⟨a',b',c',d',g'⟩
      simp [key]
    simp [inj.eq_iff]
  have h := dominates 0 0 false 69 (by decide) (fun t => if t = key v then 1 else 0)
  rw [e] at h
  exact (Profile.count_le A valid v).trans h

theorem weighted (A : Finset (Finset Arc)) (valid : ∀ S ∈ A, Profile.Valid S)
    (f : Profile.Key → ℚ) (pos : ∀ v ∈ A.image Profile.profile, 0 ≤ f v) :
    ∑ S ∈ A, f (Profile.profile S) ≤
      ∑ v ∈ A.image Profile.profile, (minimal v.m v.g v.a v.z v.e : ℚ) * f v := by
  have into : ∀ S ∈ A, Profile.profile S ∈ A.image Profile.profile :=
    fun S h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to into]
  refine sum_le_sum fun v hv => ?_
  let B := A.filter fun S => Profile.profile S = v
  have e : ∑ S ∈ B, f (Profile.profile S) = ∑ _S ∈ B, f v :=
    sum_congr rfl (fun S h => congrArg f (mem_filter.mp h).2)
  rw [e,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast physical_count A valid v) (pos v hv)

#print axioms weighted
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
