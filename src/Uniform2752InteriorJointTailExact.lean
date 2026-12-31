import Uniform2752InteriorBandCore

/-! JointTailExact2752. -/
namespace Uniform2752InteriorBandCore.Exact
set_option autoImplicit false
set_option exponentiation.threshold 512
private theorem factDiv (m n : Nat) (h : m ≤ n) : fact m ∣ fact n := by
  induction n with
  | zero => have : m = 0 := by omega
            rw [this]; exact Nat.dvd_refl _
  | succ n ih =>
    by_cases e : m = n+1
    · rw [e]; exact Nat.dvd_refl _
    · change fact m ∣ (n+1)*fact n
      exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

def tailDiv (K : Consts) (T : TailIn) (c m f : Nat) :=
  16 ^ (c+m+f) * K.ratio ^ (c-T.k) * (2*K.b*K.u)^m * fact m

theorem tailDivides (K : Consts) (T : TailIn)
    (mass : K.mass = 2^416 * fact 14) (ratio : K.ratio = 16)
    (b : K.b = 2048) (u : K.u = 32)
    (shape : 28 ≤ T.k ∨ (T.before ≤ 18 ∧ 7 ≤ T.k) ∨ (T.before ≤ 12 ∧ 4 ≤ T.k))
    (c m f : Nat) (hc : c ≤ 28) (ht : c ≤ T.before) (hm : m+f ≤ 14) :
    tailDiv K T c m f ∣ K.mass := by
  have e : 4*(c+m+f)+4*(c-T.k)+17*m ≤ 416 := by omega
  rw [tailDiv,mass,ratio,b,u,show 2*2048*32 = 2^17 from rfl,show 16 = 2^4 from rfl,
    ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
  exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 e) (factDiv _ _ (by omega))

theorem exactTail (K : Consts) (T : TailIn)
    (mass : K.mass = 2^416 * fact 14) (ratio : K.ratio = 16)
    (b : K.b = 2048) (u : K.u = 32)
    (shape : 28 ≤ T.k ∨ (T.before ≤ 18 ∧ 7 ≤ T.k) ∨ (T.before ≤ 12 ∧ 4 ≤ T.k)) :
    tailExact K T = true := by
  unfold tailExact
  dsimp only
  apply List.all_eq_true.mpr
  intro c hc
  apply List.all_eq_true.mpr
  intro m hm
  have lt := List.mem_range.mp hc
  have bound := List.mem_range.mp hm
  have h := tailDivides K T mass ratio b u shape c m (if T.force ≠ 0 then 1 else 0)
    (by omega) (by omega) (by by_cases a : T.support ≠ 0 <;> by_cases d : T.force ≠ 0 <;> simp [a,d] at bound ⊢ <;> omega)
  have e := Nat.mod_eq_zero_of_dvd h
  unfold tailDiv at e
  simp only [e,BEq.rfl,Bool.or_true]
#print axioms exactTail
#print axioms tailDivides
end Uniform2752InteriorBandCore.Exact
