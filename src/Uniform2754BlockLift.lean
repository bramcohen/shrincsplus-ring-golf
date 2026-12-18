import Uniform2754HighSourceOrbitRankProduct
import Mathlib.Data.Nat.Choose.Sum

namespace Alias29.U2754.BlockLift
open Finset
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 3500
open scoped Classical

variable {R : Type} [CommSemiring R]
def weight (k c : ℕ) (a : R) : R := (k.choose c : R) * a^(k-c)
def lift (H k d : ℕ) (a : R) (row : ℕ → R) :=
  ∑ c ∈ range (min (k+1) (H-d)), weight k c a * row c
def kept (H k d : ℕ) (a b u : R) :=
  lift H k d a (fun c => b^c * u)
def dropped (H k d : ℕ) (a b u : R) :=
  ∑ c ∈ range (k+1) with H ≤ c+d, weight k c a * (b^c * u)

theorem active_set (H k d : ℕ) :
    range (min (k+1) (H-d)) = (range (k+1)).filter (fun c => c+d < H) := by
  ext c
  simp only [mem_range,mem_filter];omega
theorem split_mass (H k d : ℕ) (a b u : R) :
    kept H k d a b u + dropped H k d a b u = (a+b)^k * u := by
  unfold kept lift dropped
  rw [active_set]
  have h := sum_filter_add_sum_filter_not (range (k+1)) (fun c => c+d < H)
    (fun c => weight k c a * (b^c*u))
  simp only [not_lt] at h
  rw [h,add_comm a b,add_pow,sum_mul]
  apply sum_congr rfl
  intro c _
  unfold weight
  ac_rfl
theorem below (H k d : ℕ) (a b u : R) (e : k+d < H) :
    kept H k d a b u = (a+b)^k * u := by
  have z : dropped H k d a b u = 0 := by
    apply sum_eq_zero
    intro i hi
    simp only [mem_filter,mem_range] at hi
    omega
  simpa only [z,add_zero] using split_mass H k d a b u
theorem saturated (H k d : ℕ) (a b u : R) (e : H ≤ d) :
    kept H k d a b u = 0 := by simp [kept,lift,Nat.sub_eq_zero_of_le e]
theorem total_degree {H k d c : ℕ} (m : c ∈ range (min (k+1) (H-d))) :
    c ≤ k ∧ c+d < H := by rw [mem_range] at m;omega
theorem summed {T : Type} (s : Finset T) (H k d : ℕ) (a : R)
    (b u : T → R) :
    ∑ t ∈ s, kept H k d a (b t) (u t) =
      lift H k d a (fun c => ∑ t ∈ s, (b t)^c * u t) := by
  unfold kept lift
  rw [sum_comm]
  simp only [mul_sum]
#print axioms summed

end
end Alias29.U2754.BlockLift

