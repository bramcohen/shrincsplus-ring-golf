import Uniform2752InteriorBandFreshCount

/-! After a positive lag a released label starts at a fixed
position. Long lags cost at most one numerator unit. At short
lags there is at most one matching suffix. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
open Finset
set_option autoImplicit false

theorem interval_upper (a n z : ℕ) : (fiber a n z).card ≤ (n+2048)/2049 := by
  refine (card_le_card_of_injOn (s := fiber a n z) (t := range ((n+2048)/2049))
    (fun x => (x-a)/2049) ?_ ?_).trans (card_range _).le
  · intro x hx
    obtain ⟨lo,hi⟩ := mem_Ico.mp (mem_filter.mp hx).1
    exact mem_range.mpr (by dsimp; omega)
  intro x hx y hy eq
  obtain ⟨lx,ex⟩ := mem_filter.mp hx
  obtain ⟨ly,ey⟩ := mem_filter.mp hy
  have := (mem_Ico.mp lx).1
  have := (mem_Ico.mp ly).1
  dsimp at eq
  omega

def released (a d z : ℕ) : ℚ := 2048 * ((fiber a (2^d) z).card : ℚ) / 2^d

theorem long_lag (a d z : ℕ) (hd : 11 ≤ d) : released a d z ≤ 1 := by
  have e : 2^d = 2048 * 2^(d-11) := by
    rw [show (2048 : ℕ) = 2^11 by decide,← pow_add,Nat.add_sub_of_le hd]
  have h := interval_upper a (2^d) z
  rw [e] at h
  have pos : 0 < 2^(d-11) := by positivity
  have b : 2048 * (fiber a (2^d) z).card ≤ 2^d := by rw [e]; omega
  rw [released,div_le_one (by positivity)]
  exact_mod_cast b

theorem short_lag (a d z : ℕ) (hd : d ≤ 10) : released a d z ≤ 2^(11-d) := by
  have h := interval_upper a (2^d) z
  have p : 2^d ≤ 1024 := Nat.pow_le_pow_right (by decide) hd
  have b : (fiber a (2^d) z).card ≤ 1 := by omega
  rw [released,div_le_iff₀ (by positivity),← pow_add,Nat.sub_add_cancel (by omega)]
  have e : ((fiber a (2^d) z).card : ℚ) ≤ 1 := by exact_mod_cast b
  linarith

#print axioms long_lag
#print axioms short_lag
end Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
