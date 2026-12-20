import Uniform2754HighSourceOrderedEventOrdPinRunStep
import Uniform2754HighSourceOrderedEventOrdPinForced

/-! Lift removal of a marked run to the product over independent dates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.RunCover
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {α : Type} [DecidableEq α]
open RunChain

variable (R : ℕ → Slice) (b : ℕ → ℚ) (r : Pin → ℝ)

def slice (U : Finset Pin) (t : ℕ) : Slice := univ.filter fun x => (t,x) ∈ U

def day (U : Finset Pin) (t : ℕ) :=
  cost ((R t)ᶜ) sh (fun _ => ((1 + b t : ℚ) : ℝ)) (fun i => r (t,i)) (slice U t)

def run (t : ℕ) (A : Slice) :=
  singleRun ((R t)ᶜ) sh (fun _ => ((1 + b t : ℚ) : ℝ)) (fun i => r (t,i)) A

def total (J : Finset ℕ) (U : Finset Pin) := ∏ t ∈ J, day R b r U t

def lift (t : ℕ) (A : Slice) := A.image (fun i => (t,i))

theorem mem_slice {i : Site} {U : Finset Pin} {t : ℕ} : i ∈ slice U t ↔ (t,i) ∈ U := by
  simp [slice]

theorem slice_diff (U : Finset Pin) (t : ℕ) (A : Slice) :
    slice (U \ lift t A) t = slice U t \ A := by
  ext i
  simp [mem_slice,lift]

theorem day_same (U : Finset Pin) {s t : ℕ} (h : s ≠ t) (A : Slice) :
    day R b r (U \ lift t A) s = day R b r U s := by
  have e : slice (U \ lift t A) s = slice U s := by
    ext i
    simp [mem_slice,lift,Ne.symm h]
  rw [day,e,day]

theorem day_nonneg (hb : ∀ t, 0 ≤ b t) (hr : ∀ p, 0 ≤ r p) (U : Finset Pin) (t : ℕ) :
    0 ≤ day R b r U t := by
  unfold day cost
  refine sum_nonneg fun _ _ => price_nonneg ?_ (fun i => hr (t,i))
  intro i
  exact_mod_cast add_nonneg zero_le_one (hb t)

theorem total_step (hb : ∀ t, 0 ≤ b t) (hr : ∀ p, 0 ≤ r p)
    {J : Finset ℕ} {t : ℕ} (ht : t ∈ J) {U : Finset Pin} {x : Site} (hx : (t,x) ∈ U) :
    total R b r J U ≤ ∑ A ∈ (slice U t).powerset with x ∈ A,
      run R b r t A * total R b r J (U \ lift t A) := by
  have hd : day R b r U t ≤ ∑ A ∈ (slice U t).powerset with x ∈ A,
      run R b r t A * day R b r (U \ lift t A) t := by
    simp only [day,run,slice_diff]
    refine cost_step ?_ (fun i => hr (t,i)) (mem_slice.mpr hx)
    intro i
    exact_mod_cast add_nonneg zero_le_one (hb t)
  unfold total
  rw [← mul_prod_erase J _ ht]
  refine (mul_le_mul_of_nonneg_right hd
    (prod_nonneg fun i _ => day_nonneg R b r hb hr U i)).trans ?_
  rw [sum_mul]
  refine le_of_eq (sum_congr rfl fun A _ => ?_)
  rw [← mul_prod_erase J (day R b r (U \ lift t A)) ht,mul_assoc]
  have e : (∏ i ∈ J.erase t, day R b r (U \ lift t A) i) =
      ∏ i ∈ J.erase t, day R b r U i :=
    prod_congr rfl fun i hi => day_same R b r U (mem_erase.mp hi).1 A
  rw [e]

#print axioms total_step
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.RunCover
