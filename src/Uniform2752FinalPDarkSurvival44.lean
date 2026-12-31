import Alias29ContactsIntervals
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.DarkSurvival44
open Short2755.Primary.RootGame.Alias29.Reentry
structure InjBound where
 step : ℕ
 cap : ℕ
 floor : ℕ
deriving DecidableEq
def sumInjFloor (t : ℕ) : List InjBound → ℕ
 | [] => 0
 | b :: bs => b.floor * ((3 * 2 ^ (t - 1 - b.step)) / 2049) + sumInjFloor t bs
def sumInjCap1024 (t : ℕ) : List InjBound → ℕ
 | [] => 0
 | b :: bs =>
     let m := t - 1 - b.step
     let cur := if 1024 ≤ 3 * 2 ^ m - 1 then b.cap * ceiling (3 * 2 ^ m) else 0
     cur + sumInjCap1024 t bs
def darkDeficitStep (k0 t : ℕ) (st : ℕ × List InjBound) : ℕ × List InjBound :=
 let span := 2 ^ (t - k0)
 let lb := (2 ^ t) / 2049 + span / 2049 + sumInjFloor t st.2
 let cap_t := span - lb
 let ubA := if t ≤ 10 then 0 else ceiling (2 ^ t)
 let ubB := ceiling span
 let ub := min span (ubA + ubB + sumInjCap1024 t st.2)
 let floor_t := span - ub
 (2 * st.1 + 3 * floor_t, { step := t, cap := cap_t, floor := floor_t } :: st.2)
def darkDeficitLoop (k0 : ℕ) : ℕ → ℕ → ℕ × List InjBound → ℕ × List InjBound
 | 0, _, st => st
 | n + 1, t, st => darkDeficitLoop k0 n (t + 1) (darkDeficitStep k0 t st)
def darkDeficitMin (k0 : ℕ) : ℕ :=
 (darkDeficitLoop k0 (44 - k0) k0 (2 ^ k0 + 1, [])).1
def darkSurvivorsMax (u k0 : ℕ) : ℕ :=
 (u - 1) * 2 ^ 44 + (2 ^ k0 + 1) * 2 ^ (44 - k0) - darkDeficitMin k0
end Uniform2754.ChainDetailed.Product.DarkSurvival44
