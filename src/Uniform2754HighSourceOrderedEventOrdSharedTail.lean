import Uniform2754HighSourceOrderedEventOrdPinTail
import Uniform2754HighSourceOrderedEventOrdSharedSeries

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open Finset ForestMass RunChain PinFlow PinFlow.Route
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable (h : Bool) (path : ℕ → Site)
  (hp : ∀ t, path (t+1) = step (path t) ((rows h).bits t))
local notation "b" => Rows.bits (rows h)
local notation "R" => fullRoots path b
local notation "Q" => (param.q : ℚ)
local notation "r" => rowR param.u param.z
local notation "F" => Frow (ForestMass.weight param)
local notation "A" => rowA param
local notation "B" => rowB param
local notation "S" => table Q r F R A B 46
local notation "e" => bearing Q r F R B S

def sharedTail (K : ℕ) := tailMass (rectangle R) (sharedTerm h path) K
def sharedMoment (j : ℕ) := moment (rectangle R) (sharedTerm h path) j

structure FiniteBudget (K : ℕ) (upper : ℕ → ℝ) (T : ℝ) : Prop where
  lower : 2 ≤ K
  layers : ∀ k ∈ Ico 2 K, sharedLayer h path k ≤ upper k
  tail : sharedTail h path K ≤ T
  fit : (∑ k ∈ Ico 2 K, upper k) + T ≤ 1987/10000

variable {K j : ℕ} {upper : ℕ → ℝ} {T : ℝ}

theorem tail_of_moment (hj : j ≤ K)
    (hm : sharedMoment h path j ≤ (Nat.choose K j : ℝ) * T) :
    sharedTail h path K ≤ T := by
  have hp : 0 < (Nat.choose K j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  exact (mul_le_mul_iff_right₀ hp).mp
    ((tail_moment (rectangle R) (sharedTerm h path) K (sharedTerm_nonneg h path) j).trans hm)

theorem shared_finite (hb : FiniteBudget h path K upper T) :
    sharedCost h path 46 ≤ 1987/10000 := by
  rw [shared_window h path (by decide : 45 ≤ 46)]
  rw [show (∑ U ∈ (rectangle R).powerset.filter (fun U => 2 ≤ U.card),
        shared R e 46 U * completion R B (rawSolo R e) U) =
        (∑ k ∈ Ico 2 K, sharedLayer h path k) + sharedTail h path K from
      finite_tail (rectangle R) (sharedTerm h path) K hb.lower]
  exact (add_le_add (sum_le_sum hb.layers) hb.tail).trans hb.fit

include hp in
theorem core_of_finite (hb : FiniteBudget h (reference h) K upper T)
    {roots : ℕ → Finset Site} (hs : ∀ t, roots t ⊆ R t)
    {n : ℕ} (hn : n ≤ 46) :
    GC Q r F roots A B n 0 ∅ ≤ 13/10 :=
  core_of_shared h path hp (shared_finite h _ hb) hs hn

#print axioms tail_of_moment
#print axioms core_of_finite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
