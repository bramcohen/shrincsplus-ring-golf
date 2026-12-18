import Alias29MassTests
import Alias29TripleSum
import Alias29Eligible
namespace Alias29.Integer
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 60000
theorem ceilProd (x y : ℕ) : ceil x y * y ≤ x+(y-1) := by
  rw [ceil,mul_comm];exact Nat.mul_div_le _ _
theorem paidLimit (p d n : ℕ) (hn : n ≤ 2^135) (hd : 0<d) (hp : p ≤ 4*d) :
    ceil (p*S) (d*n) * n ≤ 2^195 := by
  have h := ceilProd (p*S) (d*n)
  have e : ceil (p*S) (d*n) * n * d ≤ (4*S+n)*d := by
    rw [mul_assoc,mul_comm n d,add_mul,mul_right_comm 4 S d,mul_comm n d]
    exact h.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hp) (Nat.sub_le _ _))
  exact (Nat.le_of_mul_le_mul_right e hd).trans
    ((Nat.add_le_add (le_refl (4*S)) hn).trans (by decide +kernel))
theorem weightedLimit (b s k a c i p d : ℕ) (ht : k+a+c≤10) (hi : i≤k+a+c)
    (h : legalSlot b s) (hb : blocked s a c=false) (he : a+c≤6)
    (hd : 0<d) (hp : p ≤ 4*d) :
    ceil (p*S) (d*divisor b k a c) * scalar b s k a c i ≤ 2^216 := by
  have hl := h
  unfold legalSlot at hl
  have z := checkedMass b (by omega) s (by omega) h k (by omega) a (by omega)
    c (by omega) ht hb
  refine (Nat.mul_le_mul_left _ (z.2 i hi)).trans ?_
  rw [←mul_assoc,mul_right_comm]
  exact (Nat.mul_le_mul_right _ (paidLimit p d _ z.1 hd hp)).trans (by decide +kernel)
end Alias29.Integer
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
theorem smallCoef {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b u : ℕ}
    (o : Overlay b g) (hu : Width u) (hb : b<11) (hq : Fintype.card H ≤ 28)
    (a c : ℕ) (h : a+c≤6) :
    Integer.coef (rawPoly u b (Fintype.card H) o.count) a c ≤ 4*den u b^(a+c) := by
  have h1 := coefUpper o hu hb hq a c (by omega) (by omega)
  have h2 : (Integer.coef (Integer.pair 1^(Fintype.card H-o.count.k)) a c:ℚ) / 2048^(a+c) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Integer.checkedCoef (Fintype.card H-o.count.k) (by omega) a (by omega) c (by omega)
  have h3 : (2:ℚ)^(o.count.ty+o.count.tz) ≤ 4 := by
    have e : o.count.ty+o.count.tz ≤ 2 := Nat.add_le_add o.oneY o.oneZ
    exact (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) e).trans (by norm_num)
  have e := h1.trans ((mul_le_mul h2 h3 (by positivity) (by norm_num)).trans_eq (one_mul _))
  have hd : (0:ℚ) < den u b := by exact_mod_cast (rateInfo hu hb).1
  rw [div_le_iff₀ (by positivity)] at e
  exact_mod_cast e
#print axioms smallCoef
#print axioms Integer.weightedLimit
end
end Short2755.Primary.RootGame.Alias29.Reentry
