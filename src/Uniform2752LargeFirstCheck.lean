import Uniform2752LargeFirstWindow
import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
open Finset
set_option autoImplicit false

def checkWindows (K C : ℕ → ℕ) (q : ℕ) : Bool :=
  (List.range 36).all fun j => [2,3,4,5,6].all fun h =>
    let r := min h (36-j)
    decide ((K (j+10+r) + q * (2^r - 1)) * 2^(h-r) ≤ C h)

theorem checked_windows {K C : ℕ → ℕ} {q : ℕ} (ok : checkWindows K C q = true)
    (j : ℕ) (hj : j < 36) : fitsWindow K C q j := by
  intro h hh
  obtain ⟨lo,hi⟩ := mem_Icc.mp hh
  have a := List.all_eq_true.mp ok j (List.mem_range.mpr hj)
  have b : h ∈ [2,3,4,5,6] := by simp; omega
  exact of_decide_eq_true (List.all_eq_true.mp a h b)

#print axioms checked_windows
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
