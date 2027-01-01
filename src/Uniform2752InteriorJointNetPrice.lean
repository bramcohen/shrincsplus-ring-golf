import Uniform2752InteriorJointWeightScale
import Uniform2752InteriorBandArrivalLaw
import Mathlib.Tactic.FieldSimp

/-! JointNetPrice2752. -/
namespace Uniform2752InteriorBandCore.Exact
open Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival
open Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem netPrice (P c u j : ℕ) (hu : 0 < u) :
    net ((P : ℚ)/u) c j = ((P - (c+j)*u : ℕ) : ℚ) / u := by
  have h : (0 : ℚ) < u := by exact_mod_cast hu
  unfold net
  rw [sub_sub]
  by_cases e : (c+j)*u ≤ P
  · have he : ((c : ℚ) + j) * u ≤ P := by exact_mod_cast e
    rw [max_eq_left (sub_nonneg.mpr ((le_div_iff₀ h).mpr he)),
      Nat.cast_sub e, Nat.cast_mul, Nat.cast_add]
    field_simp <;> ring
  · have le : P ≤ (c+j)*u := by omega
    have he : (P : ℚ) ≤ ((c : ℚ) + j) * u := by
      exact_mod_cast le
    rw [max_eq_right (sub_nonpos.mpr ((div_le_iff₀ h).mpr he)),
      Nat.sub_eq_zero_of_le (le), Nat.cast_zero, zero_div]

theorem netProduct (P c u d n : ℕ) (hu : 0 < u) :
    (∏ j : Fin n, net ((P : ℚ)/u) c (j.val+d)) = (fall P c u d n : ℚ) / (u : ℚ)^n := by
  induction n with
  | zero => simp [fall]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    change (∏ j : Fin n, net ((P : ℚ)/u) c (j.val+d)) *
      net ((P : ℚ)/u) c (n+d) = _
    rw [ih,netPrice P c u (n+d) hu,div_mul_div_comm,fall,Nat.cast_mul,pow_succ]

theorem netTail (P c u n : ℕ) (hu : 0 < u) :
    Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival.tail (n := n) ((P : ℚ)/u) c = (fall P c u 1 n : ℚ) / (u : ℚ)^n := by
  let f : Fin (n+1) → ℚ := fun j => if j = 0 then 1 else net ((P : ℚ)/u) c j.val
  have e : (∏ j, f j) = Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival.tail (n := n) ((P : ℚ)/u) c := by
    rw [← mul_prod_erase _ f (mem_univ 0),show f 0 = 1 from if_pos rfl,one_mul]
    unfold Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival.tail
    exact prod_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
  rw [← e, Fin.prod_univ_succ, ← netProduct P c u 1 n hu]
  simp [f]

theorem compulsoryNet (K : Consts) (P c i : ℕ) (ok : Scale K) (hi : i < K.arrivals) :
    (compulsoryPrice K P c i : ℚ) / K.den =
      ∏ j : Fin i, net ((P : ℚ)/K.u) c j.val := by
  have hd : (0 : ℚ) < K.den := by exact_mod_cast ok.pos
  have hu : (0 : ℚ) < K.u := by exact_mod_cast ok.u
  rw [show (∏ j : Fin i, net ((P : ℚ)/K.u) c j.val) =
      (fall P c K.u 0 i : ℚ)/ (K.u : ℚ)^i from netProduct P c K.u 0 i ok.u,
    div_eq_div_iff hd.ne' (pow_pos hu i).ne']
  exact_mod_cast compulsoryScale K P c i ok hi

theorem extraNet (K : Consts) (P c i p : ℕ) (ok : Scale K) (hi : i < K.arrivals) :
    (extraPrice K P c i p : ℚ) / K.den =
      net ((p : ℚ)/K.u) c 0 / (2*(K.b : ℚ)*((i : ℚ)+1)) *
        Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival.tail (n := i) ((P : ℚ)/K.u) c := by
  have hd : (0 : ℚ) < K.den := by exact_mod_cast ok.pos
  have hu : (0 : ℚ) < K.u := by exact_mod_cast ok.u
  have hb : (0 : ℚ) < K.b := by exact_mod_cast ok.b
  have joinDiv (x y z : ℚ) : x / y / z = x / (y*z) := by
    simp only [div_eq_mul_inv,mul_inv_rev]; ring
  rw [netPrice p c K.u 0 ok.u, Nat.add_zero, netTail P c K.u i ok.u,
    joinDiv,div_mul_div_comm]
  have h := congrArg (Nat.cast : ℕ → ℚ) (extraScale K P c i p ok hi)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h
  rw [div_eq_div_iff hd.ne' (by positivity)]
  convert h using 1 <;> ring

#print axioms netPrice
#print axioms netProduct
#print axioms netTail
#print axioms compulsoryNet
#print axioms extraNet
end Uniform2752InteriorBandCore.Exact
