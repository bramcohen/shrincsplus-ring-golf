import Uniform2754CarrierThirdMenu

/-! Expand a diagonal seed into individual day-28 censuses. The finite
square is safe because the incoming cap is zero past the load cutoff. -/
namespace Uniform2754.CarrierDerivative.ThirdMenu
open Finset
noncomputable section
set_option maxHeartbeats 1200000

def incoming (r : ThirdMenu) (L i x b c : ℕ) : ℚ :=
  if i+x+b+c ≤ L ∧ r.group = demandGroup (b+c) then r.prior i x b c else 0

def point (u t : ℕ) : ℚ := if u = t then 1 else 0

def mass (r : ThirdMenu) (L j x i b c : ℕ) :=
  r.incoming L i x b c * (b.choose j : ℚ) * 2^j

theorem expand_seed (r : ThirdMenu) (L j x i t : ℕ) :
    r.seed L j x i t =
      ∑ b ∈ range (L+1), ∑ c ∈ range (L+1), r.mass L j x i b c * point (b-j+c) t := by
  by_cases live : i+x+j+t ≤ L ∧ r.group = demandGroup (j+t)
  · rw [seed,if_pos live.1,splitSeed,if_pos live.2,total_eq,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sum,mul_sum]
    have sub : range (j+t+1) ⊆ range (L+1) := range_mono (by omega)
    rw [← sum_subset sub (f:=fun b => ∑ c ∈ range (L+1),
      r.mass L j x i b c * point (b-j+c) t) (by
        intro b _ hb
        simp only [mem_range] at hb
        exact sum_eq_zero fun c _ => by simp [point,show b-j+c ≠ t by omega])]
    refine sum_congr rfl fun b hb => ?_
    simp only [mem_range] at hb
    by_cases hj : j ≤ b
    · rw [sum_eq_single_of_mem (j+t-b) (mem_range.mpr (by omega))]
      · simp only [mass,incoming,point,show b-j+(j+t-b) = t by omega,
          show i+x+b+(j+t-b) ≤ L by omega,show b+(j+t-b) = j+t by omega,
          live.2,if_true,and_self,Nat.cast_mul]
        ring
      · intro c _ ne
        simp [point,show b-j+c ≠ t by omega]
    · simp [mass,Nat.choose_eq_zero_of_lt (by omega : b < j)]
  · rw [seed]
    have zero : (if i+x+j+t ≤ L then (r.splitSeed j x i t : ℚ) else 0) = 0 := by
      by_cases h : i+x+j+t ≤ L
      · simp [h,splitSeed,show r.group ≠ demandGroup (j+t) from fun e => live ⟨h,e⟩]
      · simp [h]
    rw [zero]
    symm
    refine sum_eq_zero fun b _ => sum_eq_zero fun c _ => ?_
    by_cases hj : j ≤ b
    · by_cases eq : b-j+c = t
      · have miss : ¬(i+x+b+c ≤ L ∧ r.group = demandGroup (b+c)) := by
          intro h
          exact live ⟨by omega,by simpa only [show j+t = b+c by omega] using h.2⟩
        simp [mass,incoming,miss]
      · simp [point,eq]
    · simp [mass,Nat.choose_eq_zero_of_lt (by omega : b < j)]

theorem expand_return (r : ThirdMenu) (L j x i l n y : ℕ) :
    diff l (direct (1/512) n (r.seed L j x i)) y =
      ∑ b ∈ range (L+1), ∑ c ∈ range (L+1), r.mass L j x i b c *
        diff l (direct (1/512) n (point (b-j+c))) y := by
  simp only [diff,direct,expand_seed,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun t _ => ?_
  ring

#print axioms expand_return
end
end Uniform2754.CarrierDerivative.ThirdMenu
