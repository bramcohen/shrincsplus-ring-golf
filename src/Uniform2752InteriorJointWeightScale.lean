import Uniform2752InteriorJointWeightRows

/-! JointWeightScale2752. -/
namespace Uniform2752InteriorBandCore.Exact
set_option autoImplicit false
structure Scale (K : Consts) : Prop where
  den : K.den = 2*K.b*K.order*K.u^K.arrivals
  exactDiv : ∀ i, i < K.arrivals → (i+1) ∣ K.order
  u : 0 < K.u
  b : 0 < K.b
  pos : 0 < K.den

theorem scaleOfShape (K : Consts) (a : K.arrivals = 14) (r : K.order = 360360)
    (u : K.u = 32) (b : K.b = 2048) (d : K.den = 1742594033425311077588470333440) :
    Scale K := by
  constructor
  · rw [a,r,u,b,d]
  · rw [a,r]
    exact fun i hi => (by decide +kernel : ∀ j : Fin 14, j.val + 1 ∣ 360360) ⟨i,hi⟩
  · omega
  · omega
  · omega

def compulsoryPrice (K : Consts) (P c i : Nat) :=
  fall P c K.u 0 i * (K.den / K.u^i)
def extraPrice (K : Consts) (P c i p : Nat) :=
  (p - c*K.u) * (fall P c K.u 1 i * (K.order / (i+1)) * K.u^(K.arrivals-(i+1)))

theorem compulsoryScale (K : Consts) (P c i : Nat) (ok : Scale K) (hi : i < K.arrivals) :
    compulsoryPrice K P c i * K.u^i = fall P c K.u 0 i * K.den := by
  have hd : K.u^i ∣ K.den := by
    rw [ok.den]
    exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow _ (Nat.le_of_lt hi)) _
  rw [compulsoryPrice,Nat.mul_assoc,Nat.div_mul_cancel hd]

theorem extraScale (K : Consts) (P c i p : Nat) (ok : Scale K) (hi : i < K.arrivals) :
    extraPrice K P c i p * (2*K.b*(i+1)*K.u^(i+1)) =
      (p - c*K.u) * fall P c K.u 1 i * K.den := by
  calc
    _ = (p - c*K.u) * fall P c K.u 1 i *
        (2*K.b*(K.order/(i+1)*(i+1))*(K.u^(K.arrivals-(i+1))*K.u^(i+1))) := by
      unfold extraPrice
      ac_rfl
    _ = _ := by
      rw [Nat.div_mul_cancel (ok.exactDiv i hi), ← Nat.pow_add, Nat.sub_add_cancel hi, ok.den]
theorem compulsoryPrice_le (K : Consts) (P c i R : Nat) (ok : Scale K)
    (hi : i < K.arrivals) (hP : P ≤ K.u * R) :
    compulsoryPrice K P c i ≤ K.den * R ^ i := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos ok.u)
  rw [compulsoryScale K P c i ok hi]
  calc
    fall P c K.u 0 i * K.den ≤ (K.u * R) ^ i * K.den :=
      Nat.mul_le_mul_right _ (fall_le_pow P c K.u 0 i _ hP)
    _ = (K.den * R ^ i) * K.u ^ i := by
      rw [Nat.mul_pow]
      ac_rfl

theorem extraPrice_mul_le (K : Consts) (P c i p R : Nat) (ok : Scale K)
    (hi : i < K.arrivals) (hP : P ≤ K.u * R) (hp : p ≤ K.u * R) :
    extraPrice K P c i p * (2 * K.b * (i + 1)) ≤ K.den * R ^ (i + 1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos ok.u)
  rw [Nat.mul_assoc (extraPrice K P c i p), extraScale K P c i p ok hi]
  calc
    (p - c * K.u) * fall P c K.u 1 i * K.den ≤
        (K.u * R) * (K.u * R) ^ i * K.den :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul ((Nat.sub_le _ _).trans hp)
        (fall_le_pow P c K.u 1 i _ hP))
    _ = (K.den * R ^ (i + 1)) * K.u ^ (i + 1) := by
      rw [← Nat.pow_succ' (K.u * R) i, Nat.mul_pow]
      ac_rfl

#print axioms compulsoryPrice_le
#print axioms extraPrice_mul_le

#print axioms scaleOfShape
#print axioms compulsoryScale
#print axioms extraScale
end Uniform2752InteriorBandCore.Exact
