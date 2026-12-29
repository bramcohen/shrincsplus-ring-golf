import Uniform2752InteriorBandWindowRate
import Uniform2752InteriorBandRoundPrice

/-! Before the first marker slot the only donors are the two
singletons. The later one is live whenever the earlier one is. -/
namespace Uniform2752InteriorBandRates
open Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
set_option autoImplicit false

def countLive (v : List ℕ) := (v.filter (· ≠ 0)).length

theorem first_pair (K : Consts) (even : 2 * (K.alpha/2) = K.alpha) (x y : ℕ)
    (live : x ≠ 0 → y ≠ 0) :
    let v := [x,y]
    let b := vmax v * countLive v
    let a := (firstTwo K v).1
    x+y ≤ b ∧ x*K.alpha ≤ b*a.getD 0 0 ∧ y*K.alpha ≤ b*a.getD 1 0 := by
  have hx : x ≤ vmax [x,y] := le_vmax (by simp)
  have hy : y ≤ vmax [x,y] := le_vmax (by simp)
  dsimp only
  by_cases u : x = 0
  · subst x
    by_cases w : y = 0
    · simp [w]
    simpa [countLive,firstTwo,w] using And.intro hy (Nat.mul_le_mul_right K.alpha hy)
  have w := live u
  have e : vmax [x,y] * 2 * (K.alpha/2) = vmax [x,y] * K.alpha := by
    rw [Nat.mul_assoc,even]
  simp only [countLive,firstTwo,List.filter_cons,decide_eq_true_eq,if_pos u,if_pos w,
    List.filter_nil,List.length_cons,List.length_nil]
  change x+y ≤ vmax [x,y]*2 ∧ x*K.alpha ≤ vmax [x,y]*2*(K.alpha/2) ∧
    y*K.alpha ≤ vmax [x,y]*2*(K.alpha/2)
  rw [e]
  exact ⟨by omega,Nat.mul_le_mul_right _ hx,Nat.mul_le_mul_right _ hy⟩

theorem scaled (n b d c : ℕ) (hd : 0 < d) (hc : 0 < c) (h : n ≤ b) :
    (n : ℚ) / d ≤ (cdiv (b*c) d : ℚ) / c := by
  rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,← Nat.cast_mul]
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_right c h))
    (by positivity)).trans (Fees.round_up _ _ hd)

theorem ratio {n b r a d c : ℕ} (hd : 0 < d) (hc : 0 < c) (ha : 0 < a)
    (h : n*a ≤ b*r) :
    (n : ℚ) / d ≤ (cdiv (b*c) d : ℚ) / c * (r / (a : ℚ)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (scaled b b d c hd hc le_rfl) (by positivity))
  rw [div_mul_div_comm]
  field_simp
  exact_mod_cast h

theorem first_price (K : Consts) (even : 2 * (K.alpha/2) = K.alpha)
    (ha : 0 < K.alpha) (hd : 0 < K.unit) (hc : 0 < K.cost)
    (x y : ℕ) (live : x ≠ 0 → y ≠ 0) :
    let a := firstTwo K [x,y]
    let H := (a.2.1 : ℚ) / K.cost
    (x : ℚ) / K.unit + (y : ℚ) / K.unit ≤ H ∧
    (x : ℚ) / K.unit ≤ H * ((a.1.getD 0 0 : ℚ) / K.alpha) ∧
    (y : ℚ) / K.unit ≤ H * ((a.1.getD 1 0 : ℚ) / K.alpha) := by
  obtain ⟨plain,dx,dy⟩ := first_pair K even x y live
  refine ⟨?_,ratio hd hc ha dx,ratio hd hc ha dy⟩
  rw [← add_div,← Nat.cast_add]
  exact scaled _ _ _ _ hd hc plain

#print axioms first_price
#print axioms first_pair
#print axioms scaled
end Uniform2752InteriorBandRates
