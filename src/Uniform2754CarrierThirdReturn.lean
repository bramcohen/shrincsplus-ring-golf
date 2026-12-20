import Uniform2754CarrierThirdLane
import Uniform2754CarrierLaneDerivative

/-! Fix the output demand and diagonal exponent. At most one total
reuse count remains, giving the same derivative as a one-pool roll. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.TwoPool
open Finset _root_.Uniform2754.CarrierDerivative
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

def atom (t h : ℕ) : ℚ := if t = h then 1 else 0

def value (w : Block) (t y : ℕ) :=
  w.rank * w.marker * diff w.returns
    (_root_.Uniform2754.CarrierDerivative.direct (1/512) w.departures (atom t)) y

theorem single (w : Block) (t y : ℕ) :
    value w t y =
    if y ≤ t ∧ w.returns ≤ t-y ∧ t-y-w.returns ≤ w.departures then
      (t.choose (t-y) : ℚ) * ((t-y).factorial : ℚ) * localFee false w (t-y) else 0 := by
  have eq := OnePool.physical false w 0 y t (atom t)
    (fun h hh => by simp [atom,ne_of_lt hh])
  rw [sum_eq_single_of_mem t (mem_range.mpr (Nat.lt_succ_self t)),
    show atom t t = 1 by simp [atom],one_mul,OnePool.lane_eq] at eq
  · change _ = value w t y at eq
    rw [← eq]
    split
    · rename_i h
      rw [sum_eq_single_of_mem (t-y-w.returns) (mem_range.mpr (by omega))]
      · rw [show w.returns+(t-y-w.returns) = t-y by omega,if_pos (by omega),
          rise_choose,Nat.cast_mul,Nat.add_sub_of_le h.1]
      · intro r _ hr
        rw [if_neg (by omega)]
    · rename_i h
      refine sum_eq_zero fun r hr => ?_
      rw [if_neg (by simp only [mem_range] at hr; omega)]
  · intro h _ ne
    simp [atom,Ne.symm ne]

def band (k p d i a b : ℕ) := i=k ∧ a=p ∧ b=d

variable {R : Type*} [CommSemiring R]

theorem fixed (ι : ℚ →+* R) (D : R) (w : Block) (x b c j d : ℕ) (hj : j ≤ b) :
    (∑ r ∈ range (b-j+c+1),
      ((b-j+c).choose r : R) * D^(b-j+c-r) *
        ι (paid (band w.k (w.fresh+w.early) d) w x b c r)) =
    let offset := w.marks-w.early+x+j
    let y := d-offset
    if offset ≤ d then D^y * ι (value w (b-j+c) y) else 0 := by
  let u := w.marks-w.early+x+j
  let t := b-j+c
  change (∑ r ∈ range (t+1), (t.choose r : R) * D^(t-r) * ι _) =
    if u ≤ d then D^(d-u) * ι (value w t (d-u)) else 0
  have miss (r : ℕ) (hr : r ≤ t) (ne : u+(t-r) ≠ d) :
      paid (band w.k (w.fresh+w.early) d) w x b c r = 0 := by
    rw [paid,if_neg]
    unfold band
    unfold u t at *
    omega
  by_cases ok : u ≤ d ∧ d-u ≤ t
  · rw [if_pos ok.1,sum_eq_single_of_mem (t-(d-u)) (mem_range.mpr (by omega))]
    · have eq : w.marks-w.early+x+(b+c-(t-(d-u))) = d := by unfold u t at *; omega
      rw [single,paid,show t-(t-(d-u)) = d-u by omega]
      simp only [band,eq,ok.2,true_and,and_true]
      split <;> simp only [map_zero,mul_zero,map_mul,map_natCast]
      ring
    · intro r hr ne
      rw [miss r (Nat.le_of_lt_succ (mem_range.mp hr)) (by simp only [mem_range] at hr; omega),
        map_zero,mul_zero]
  · rw [sum_eq_zero]
    · split
      · rw [single,if_neg (by omega),map_zero,mul_zero]
      · rfl
    · intro r hr
      rw [miss r (Nat.le_of_lt_succ (mem_range.mp hr)) (by omega),map_zero,mul_zero]

theorem grouped (ι : ℚ →+* R) (A B C D E : R) (hc : C = D+E)
    (w : Block) (x b c d : ℕ) (Z : Finset Census)
    (hz : ∀ z, z ∈ Z ↔ slice (band w.k (w.fresh+w.early) d) z) :
    (∑ z ∈ Z, ι (lane false w (source w x b c) z) * moment A B C D z) =
    A^(w.fresh+w.early) * B^(w.marks-w.early+x) *
    ∑ j ∈ range (b+1), (b.choose j : R) * E^j *
      (let u := w.marks-w.early+x+j
       if u ≤ d then D^(d-u) * ι (value w (b-j+c) (d-u)) else 0) := by
  rw [diagonal ι A B C D E hc _ Z hz]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [← fixed ι D w x b c j d (Nat.le_of_lt_succ (mem_range.mp hj)),mul_sum]
  refine sum_congr rfl fun r _ => ?_
  ring

#print axioms grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.TwoPool
