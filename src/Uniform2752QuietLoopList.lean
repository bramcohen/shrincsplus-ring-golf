import Mathlib.Algebra.BigOperators.Ring.Finset
import Uniform2752QuietLoop
namespace Uniform2754.ChainDetailed.Product.DarkSurvival44
open Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000
def stepCap (k0 t : ℕ) (st : ℕ × List InjBound) : ℕ :=
 let span := 2 ^ (t - k0)
 span - ((2 ^ t) / 2049 + span / 2049 + sumInjFloor t st.2)
def loopFloor (k0 T m : ℕ) : ℕ := stepFloor k0 (k0 + m) (darkDeficitLoop k0 m k0 (T, []))
def loopCap (k0 T m : ℕ) : ℕ := stepCap k0 (k0 + m) (darkDeficitLoop k0 m k0 (T, []))
theorem loop_snd_succ (k0 T n : ℕ) :
  (darkDeficitLoop k0 (n + 1) k0 (T, [])).2 =
   { step := k0 + n, cap := loopCap k0 T n, floor := loopFloor k0 T n } ::
    (darkDeficitLoop k0 n k0 (T, [])).2 := by
 rw [darkDeficitLoop_succ]
 rfl
theorem sumInjFloor_loop (k0 T t : ℕ) : ∀ n : ℕ,
  sumInjFloor t (darkDeficitLoop k0 n k0 (T, [])).2 =
   ∑ m ∈ range n, loopFloor k0 T m * ((3 * 2 ^ (t - 1 - (k0 + m))) / 2049) := by
 intro n
 induction n with
 | zero => rfl
 | succ n ih =>
   rw [loop_snd_succ, Finset.sum_range_succ, ← ih]
   show loopFloor k0 T n * ((3 * 2 ^ (t - 1 - (k0 + n))) / 2049) + _ = _
   exact Nat.add_comm _ _
theorem sumInjCap1024_loop (k0 T t : ℕ) : ∀ n : ℕ,
  sumInjCap1024 t (darkDeficitLoop k0 n k0 (T, [])).2 =
   ∑ m ∈ range n, (if 3 * 2 ^ (t - 1 - (k0 + m)) ≤ 1024 then 0
     else loopCap k0 T m * ceiling (3 * 2 ^ (t - 1 - (k0 + m)))) := by
 intro n
 have hc : ∀ y : ℕ, (1024 ≤ 3 * y - 1) ↔ ¬ (3 * y ≤ 1024) := fun y => by omega
 induction n with
 | zero => rfl
 | succ n ih =>
   rw [loop_snd_succ, Finset.sum_range_succ, ← ih]
   show (if 1024 ≤ 3 * 2 ^ (t - 1 - (k0 + n)) - 1 then
    loopCap k0 T n * ceiling (3 * 2 ^ (t - 1 - (k0 + n))) else 0) + _ = _
   by_cases h : 3 * 2 ^ (t - 1 - (k0 + n)) ≤ 1024
   · have h' : ¬ (1024 ≤ 3 * 2 ^ (t - 1 - (k0 + n)) - 1) := fun hh => ((hc _).mp hh) h
     rw [if_neg h', if_pos h]
     exact Nat.add_comm _ _
   · have h' : 1024 ≤ 3 * 2 ^ (t - 1 - (k0 + n)) - 1 := (hc _).mpr h
     rw [if_pos h', if_neg h]
     exact Nat.add_comm _ _
#print axioms loop_snd_succ
#print axioms sumInjFloor_loop
#print axioms sumInjCap1024_loop
end Uniform2754.ChainDetailed.Product.DarkSurvival44
