import Uniform2752TerminalPalette

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate
open Contacts Paths Finset Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def twoRates (q a b : ℕ) : Polynomial ℕ :=
  1 + C a * Polynomial.X + C b * Polynomial.X^(q+1)

def ageRate (u b q a t : ℕ) : Polynomial ℕ :=
  twoRates q (rateUnit u b false a t) (rateUnit u b true a t)

theorem rates_mono (q : ℕ) {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d) :
    Below (twoRates q a b) (twoRates q c d) := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hb
  refine ⟨C x * Polynomial.X + C y * Polynomial.X^(q+1), ?_⟩
  simp only [twoRates, map_add]
  ring

theorem arrival_ages (u b q k x y z ty tz : ℕ) :
    arrivalPoly ⟨k,x,y,z,0,ty,tz⟩ u b q =
      aged (ageRate u b q 2) y ty * aged (ageRate u b q 3) z tz *
        twoRates q (num u b) (num u b) ^ (q-k-x-y-z) := by
  simp [arrivalPoly, blockProduct, erased, trim, aged, ageRate, twoRates]

theorem arrival_peak (u b q k y : ℕ) :
    arrivalPoly (peakWindow q k y) u b q =
      bestAge (ageRate u b q 2) y * bestAge (ageRate u b q 3) (q-k-y) := by
  unfold peakWindow
  rw [arrival_ages]
  simp [bestAge]

theorem age_redistribute (Y Z : ℕ → Polynomial ℕ) (S : Polynomial ℕ)
    (hy : Below (Y 1) (Z 1)) (hs : Below S (Z 1)) (h0 : Below 1 (Z 1))
    (h12 : Below (Z 1) (Z 2)) (h24 : Below (Z 2) (Z 4))
    (y z s x : ℕ) :
    Below (bestAge Y y * bestAge Z z * S ^ s)
      (bestAge Y (min y 2) * bestAge Z (z+(y-2+s+x))) := by
  rw [age_clip Y y]
  have h := (((Below.refl (bestAge Y (min y 2))).mul (hy.pow (y-2))).mul
    (Below.refl (bestAge Z z))).mul (hs.pow s)
  refine h.trans ?_
  have more : Below 1 (Z 1 ^ x) := by simpa using h0.pow x
  have ext := (Below.refl (bestAge Y (min y 2))).mul
    (age_extend Z h12 h24 z (y-2+s+x))
  refine Below.trans ?_ ext
  rw [pow_add, pow_add]
  have m := (Below.refl (bestAge Y (min y 2) * Z 1 ^ (y-2) * bestAge Z z * Z 1 ^ s)).mul more
  rw [mul_one, show bestAge Y (min y 2) * Z 1 ^ (y-2) * bestAge Z z * Z 1 ^ s * Z 1 ^ x =
    bestAge Y (min y 2) * (bestAge Z z * (Z 1 ^ (y-2) * Z 1 ^ s * Z 1 ^ x)) by ring] at m
  exact m

theorem three_poly (u b q k x y z ty tz : ℕ)
    (hs : num u b ≤ 2 * (den u b / 4096)) (fit : k+x+y+z ≤ q)
    (hy : ty < 4) (hz : tz < 4) (ey : y = 0 → ty = 0) (ez : z = 0 → tz = 0) :
    Below (arrivalPoly ⟨k,x,y,z,0,ty,tz⟩ u b q)
      (arrivalPoly (peakWindow q k (min y 2)) u b q) := by
  let Y := ageRate u b q 2
  let Z := ageRate u b q 3
  let S := twoRates q (num u b) (num u b)
  have y12 : Below (Y 1) (Y 2) := by
    apply rates_mono <;> norm_num [rateUnit, enter] <;> omega
  have y24 : Below (Y 2) (Y 4) := by
    apply rates_mono <;> norm_num [rateUnit, enter] <;> omega
  have z12 : Below (Z 1) (Z 2) := by
    apply rates_mono <;> norm_num [rateUnit, enter] <;> omega
  have z24 : Below (Z 2) (Z 4) := by
    apply rates_mono <;> norm_num [rateUnit, enter] <;> omega
  have yz : Below (Y 1) (Z 1) := by
    apply rates_mono <;> norm_num [rateUnit, enter] <;> omega
  have sz : Below S (Z 1) := by
    apply rates_mono <;> simpa [rateUnit, enter] using hs
  have one : Below 1 S := by
    refine ⟨C (num u b) * Polynomial.X + C (num u b) * Polynomial.X^(q+1), ?_⟩
    exact add_assoc _ _ _
  rw [arrival_ages, arrival_peak]
  have h := ((age_peak Y y12 y24 y ty hy ey).mul (age_peak Z z12 z24 z tz hz ez)).mul
    (Below.refl (S ^ (q-k-x-y-z)))
  have r := age_redistribute Y Z S yz sz (one.trans sz) z12 z24 y z (q-k-x-y-z) x
  rw [show z+(y-2+(q-k-x-y-z)+x) = q-k-min y 2 by omega] at r
  exact h.trans r

#print axioms rates_mono
#print axioms arrival_ages
#print axioms arrival_peak
#print axioms age_redistribute
#print axioms three_poly

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate
