import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
/-!
The once-only flag bound from four term bounds (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.  Imports Linarith, Ring and Real.Basic only.

Real-arithmetic step that closes the upper side of the one-date step once the pieces exist: with the exact decompositions
`Zplain = Z0 + T1 + T2 + T3 + T4`   (no-site-occupied gas plus the four first-occupied terms) and
`Zflag  = Zplain + (X - 1) * (T1 + T2 + T3 + T4)`   (`flag_first_occ_sum`),
and upper bounds `Z0 <= B0`, `Tk <= Bk`, `1 <= X`, one gets `Zflag <= B0 + X * (B1 + B2 + B3 + B4)`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem flag_bound_four (X Zplain Zflag Z0 T1 T2 T3 T4 B0 B1 B2 B3 B4 : ℝ) (hX : 1 ≤ X)
    (hplain : Zplain = Z0 + T1 + T2 + T3 + T4)
    (hflag : Zflag = Zplain + (X - 1) * (T1 + T2 + T3 + T4))
    (h0 : Z0 ≤ B0) (h1 : T1 ≤ B1) (h2 : T2 ≤ B2) (h3 : T3 ≤ B3) (h4 : T4 ≤ B4) :
    Zflag ≤ B0 + X * (B1 + B2 + B3 + B4) := by
  have hs : T1 + T2 + T3 + T4 ≤ B1 + B2 + B3 + B4 := by linarith
  have hm : (X - 1) * (T1 + T2 + T3 + T4) ≤ (X - 1) * (B1 + B2 + B3 + B4) :=
    mul_le_mul_of_nonneg_left hs (by linarith)
  have : Zflag = Z0 + (T1 + T2 + T3 + T4) + (X - 1) * (T1 + T2 + T3 + T4) := by rw [hflag, hplain]; ring
  nlinarith [this, hm, h0, hs]

#print axioms flag_bound_four
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
