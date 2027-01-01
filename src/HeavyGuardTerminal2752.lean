import HeavyGuardColumns2752
import HeavyWordRoute2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace GuardPower
open Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts PhysicalRanks

def amount (c r n : ℕ) : ℚ :=
  (allCounts c n : ℚ) / (1020^(1+c+n) * (n.factorial : ℚ)) * ((r:ℚ)/2048)^n

def total (c r : ℕ) := ∑ i : Fin 5, amount c r i.val

def clip (c r : ℕ) := min 1 (total c r)

theorem clip_nn (c r : ℕ) : 0 ≤ clip c r := by
  refine le_min zero_le_one (sum_nonneg fun i _ => ?_)
  unfold amount
  positivity

theorem clip_le (c r : ℕ) : clip c r ≤ 1 := min_le_left ..

theorem clip_mono (c : ℕ) : Monotone (clip c) := by
  intro r s h
  refine min_le_min le_rfl (sum_le_sum fun i _ => ?_)
  unfold amount
  gcongr

theorem bounded {x K : ℚ} {c r : ℕ} (nn : 0 ≤ K)
    (free : x ≤ K) (guarded : x ≤ K * total c r) : x ≤ K * clip c r := by
  unfold clip
  rw [mul_min_of_nonneg _ _ nn,mul_one]
  exact le_min free guarded

open Reentry.LargePort.MiddleBook

def attach (v : WordTariff.Data) (R : Bool → ℕ) : WordTariff.Data :=
  { v with guard := fun b c => clip c.val (R b), guard_nn := fun _ _ => clip_nn .. }

theorem guard_rate (v : WordTariff.Data) (R : Bool → ℕ) (k : Fin 3) (j : ℕ)
    (b : Bool) (c : Fin 34) :
    (WordTariff.rates (WordTariff.exactData (attach v R)) k j).guard b c =
      clip c.val (R b) := rfl

#print axioms clip_nn
#print axioms clip_le
#print axioms clip_mono
#print axioms bounded
#print axioms guard_rate
end GuardPower
end
end Uniform2752.Heavy.Middle
