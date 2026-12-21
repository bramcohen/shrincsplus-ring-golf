import Uniform2754ChainRepairGapOriginValuesLinear
import Uniform2754ChainRepairGapOriginValuesTwo
import Uniform2754ChainRepairGapOriginValuesThree
import Uniform2754ChainRepairGapOriginTier
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {n u k : ℕ} {s : Summary}



open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest

def initialValue (c r : ℕ) : ℤ :=
  match c with
  | 1 => (valuesLinear[r]?).getD 0
  | 2 => (valuesTwo[r]?).getD 0
  | 3 => (valuesThree[r]?).getD 0
  | _ => 0

theorem initialValue_eq {c r : ℕ} (hp : 0 < c) (hc : c < 4) (hr : r ≤ 73) :
    originSum c r = initialValue c r := by
  interval_cases c
  · exact valuesLinear_eq r hr
  · exact valuesTwo_eq r hr
  · exact valuesThree_eq r hr

theorem initialValue_nonneg {c r : ℕ} (hc : c < 4) (hr : r ≤ 73) :
    0 ≤ initialValue c r := by
  have test : ∀ i : Fin 4, ∀ j : Fin 74, 0 ≤ initialValue i.val j.val := by decide +kernel
  exact test ⟨c,hc⟩ ⟨r,Nat.lt_succ_of_le hr⟩

def initialCharge (V : Tier → ℚ) (c r : ℕ) :=
  V (initialTier r) * ((initialValue c r : ℚ) / originDen r)

theorem initial_estimate {c : ℕ} (hp : 0 < c) (hc : c < 4) (hn : n ≤ 73)
    (V : Tier → ℚ) (pos : ∀ t, 0 ≤ V t) :
    Estimate n u n 0 c
      (fun s r => if Tier.ok n (grouping n c s r) then V (grouping n c s r) else 0)
      (fun _ => originQ n (tierCap n V) (initialCharge V c)) (fun _ => tierCap n V) := by
  apply tier_estimate hc V _ (fun t _ => pos t)
  · intro r hr
    exact mul_nonneg (pos _) (div_nonneg
      (by exact_mod_cast initialValue_nonneg hc (hr.trans hn)) (Nat.cast_nonneg _))
  · intro r hr
    rw [prefixPower_zero,initialValue_eq hp hc (hr.trans hn)]
    exact le_rfl

#print axioms initial_estimate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
