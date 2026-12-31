import Uniform2752QuietTotalBound
import Uniform2752FinalPDarkSurvival44
namespace Uniform2754.ChainDetailed.Product.DarkSurvival44
open Short2755.Primary.RootGame.Alias29.Reentry
set_option autoImplicit false
def stepFloor (k0 t : ℕ) (st : ℕ × List InjBound) : ℕ :=
 let span := 2 ^ (t - k0)
 let ubA := if t ≤ 10 then 0 else ceiling (2 ^ t)
 let ubB := ceiling span
 span - min span (ubA + ubB + sumInjCap1024 t st.2)
theorem darkDeficitStep_fst (k0 t : ℕ) (st : ℕ × List InjBound) :
 (darkDeficitStep k0 t st).1 = 2 * st.1 + 3 * stepFloor k0 t st := rfl
theorem darkDeficitLoop_succ (k0 : ℕ) : ∀ (n t : ℕ) (st : ℕ × List InjBound),
  darkDeficitLoop k0 (n + 1) t st = darkDeficitStep k0 (t + n) (darkDeficitLoop k0 n t st) := by
 intro n
 induction n with
 | zero => intro t st; rfl
 | succ n ih =>
   intro t st
   have h : t + 1 + n = t + (n + 1) := by omega
   show darkDeficitLoop k0 (n + 1) (t + 1) (darkDeficitStep k0 t st) = _
   rw [ih, h]
   rfl
theorem darkDeficitLoop_fst (k0 : ℕ) (st : ℕ × List InjBound) : ∀ n : ℕ,
  (darkDeficitLoop k0 n k0 st).1 =
   totalSeq st.1 (fun m => 3 * stepFloor k0 (k0 + m) (darkDeficitLoop k0 m k0 st)) n := by
 intro n
 induction n with
 | zero => rfl
 | succ n ih =>
   rw [darkDeficitLoop_succ, darkDeficitStep_fst, totalSeq, ih]
#print axioms darkDeficitLoop_succ
#print axioms darkDeficitLoop_fst
end Uniform2754.ChainDetailed.Product.DarkSurvival44
