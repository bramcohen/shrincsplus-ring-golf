import Uniform2752InteriorBandLagRows
import Uniform2752InteriorBandBasicRate
import Uniform2752InteriorBandRoundPrice

/-! Read the unreduced site numerator as a rational sum, then
apply the single upward rounding at the site. -/
namespace Uniform2752InteriorBandRates
open Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
open Uniform2752InteriorBandTransport
noncomputable section
set_option autoImplicit false

def value (x : Rat) := (x.1 : ℚ) / x.2

theorem value_add {x y : Rat} (hx : 0 < x.2) (hy : 0 < y.2) :
    0 < (radd x y).2 ∧ value (radd x y) = value x + value y := by
  refine ⟨Nat.mul_pos hx hy,?_⟩
  simp only [radd,value]
  push_cast
  field_simp

theorem bill_round {K : Consts} (a : 0 < K.alpha) (u : 0 < K.u) (T : ℕ)
    (v : Rat) (d : 0 < v.2) :
    value v + (T : ℚ) / K.alpha ≤
      (cdiv (K.u * (v.1 * K.alpha + T * v.2)) (v.2 * K.alpha) : ℚ) / K.u := by
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (Fees.round_up _ _ (Nat.mul_pos d a))
  unfold value
  push_cast
  field_simp

def extra (I : Inputs) (s : ℕ) (z : Bool) :=
  (if s ≥ 11 then I.e else 0) + (if 11 ≤ s ∧ s ≤ 14 ∧ I.u = 16 then 2 else 0) +
    (if z then 2 * I.e else 0)

def directFee (I : Inputs) (s : ℕ) :=
  if I.j+10 ≤ s ∧ s ≤ I.j+19 then value (I.direct.getD (s-I.j) (0,1)) else 0

theorem site_bill {K : Consts} {I : Inputs} (h : Positive K I) (v : List (List ℕ))
    (s b f : ℕ) (z : Bool) (live : 1024 < I.u * 2^s) :
    value (basic I.u I.q s) + (extra I s z : ℚ) +
       (directFee I s + (fast (I.tables z) z (incoming v s b f z) : ℚ) / K.alpha) ≤
      (site K I v s b f z : ℚ) / K.u := by
  obtain ⟨pos,eq⟩ := basic_spec h.u h.q s
  obtain ⟨d,e⟩ := value_add pos (show 0 < ((extra I s z,1) : Rat).2 from Nat.zero_lt_one)
  have one : value (extra I s z,1) = extra I s z := by simp [value]
  rw [one] at e
  rw [← e,← add_assoc,site]
  dsimp only
  rw [if_neg (eq.mpr live)]
  unfold directFee
  by_cases m : I.j+10 ≤ s ∧ s ≤ I.j+19
  · obtain ⟨d',e'⟩ := value_add d (h.direct (s-I.j) (by omega))
    rw [if_pos m,← e']
    simp only [if_pos m]
    exact bill_round h.alpha h.scale _ _ d'
  simp only [if_neg m,add_zero]
  exact bill_round h.alpha h.scale _ _ d

#print axioms site_bill
end
end Uniform2752InteriorBandRates
