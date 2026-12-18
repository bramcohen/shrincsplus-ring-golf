import Uniform2754CallsSharpRetry
import Uniform2754CallsStopped

/-! The tighter width charges apply to the same adaptive stopped
search, with no changes to its probability assumptions. -/
namespace Uniform2754.Calls.Wire
open Uniform2754.Calls.Sharp
open Uniform2754.Signing (Sr signs)
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 480000

variable {w : Width} {p : Place}
section
variable {visit : Draw → Visit w} {fail : Draw → Bool}

theorem Follows.sharp {x : Bases} {r : Request} (ok : Follows w p x r visit fail)
    (extra : Draw → ℕ) (he : ∀ h, extra h ≤ allowance)
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hc : s ≤ (upperStages u : ℝ)) (hu : 0 ≤ u) :
    stage visit extra fail s u ≤ (Sharp.charge w u : ℝ) := by
  have hz : 0 ≤ (price w : ℝ) :=
    (pow_nonneg (zero_le_one.trans rate_one) _).trans (price_le w)
  have hp : 0 ≤ (Sr 0 : ℝ) := by exact_mod_cast zero_le_one.trans (signs.1 0 (by decide)).1
  refine (paid visit extra fail he ok.moment ok.failure hs (by exact_mod_cast hu : 0 ≤ (u : ℝ))).trans ?_
  rw [Sharp.charge,Rat.cast_mul,Rat.cast_add,Rat.cast_mul,Rat.cast_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hc hp) le_rfl) hz

section
variable {x : Draw → Bases} {r : Draw → Request} {mass : Draw → ℝ}
    (c : History w p x r mass visit fail)

include c in
theorem History.sharp (extra : Draw → ℕ) (he : ∀ h, mass h ≠ 0 → extra h ≤ allowance)
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hc : s ≤ (upperStages u : ℝ)) (hu : 0 ≤ u) :
    (𝔼 h, mass h * payment (visit h) (extra h) (fail h) s u) ≤
      (𝔼 h, mass h) * ((Sharp.charge w u : ℚ) : ℝ) := by
  rw [resample (searchAt w p),expect_mul]
  refine expect_le_expect fun h _ => ?_
  change (𝔼 g, mass (newDraw w p h g) * payment (visit (newDraw w p h g))
    (extra (newDraw w p h g)) (fail (newDraw w p h g)) s u) ≤ _
  simp only [c.stable h,← mul_expect]
  by_cases m : mass h = 0
  · simp [m]
  have a (g : Draw) : extra (newDraw w p h g) ≤ allowance :=
    he _ (by rw [c.stable h g]; exact m)
  exact mul_le_mul_of_nonneg_left ((c.fresh h m).sharp _ a hs hc hu) (c.nonneg h)

end
end

variable {x : Table → Bases} {r : Table → Request} {mass : Table → ℝ}
    {visit : Table → Visit w} {fail : Table → Bool}

theorem Physical.sharp (c : Physical w p x r mass visit fail) (extra : Table → ℕ)
    (he : ∀ t, mass t ≠ 0 → extra t ≤ allowance)
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hc : s ≤ (upperStages u : ℝ)) (hu : 0 ≤ u) :
    (𝔼 t, mass t * payment (visit t) (extra t) (fail t) s u) ≤
      (𝔼 t, mass t) * ((Sharp.charge w u : ℚ) : ℝ) := by
  rw [← packets_law (fun t => mass t * payment (visit t) (extra t) (fail t) s u),
    ← packets_law mass]
  exact c.history.sharp (extra ∘ packets) (fun h => he (packets h)) hs hc hu

theorem stopped_charge (hn : ∀ t, 0 ≤ mass t) (hm : Unread w p mass)
    (hx : Unread w p x) (hr : Unread w p r) (extra : Table → ℕ)
    (he : ∀ t, mass t ≠ 0 → extra t ≤ allowance)
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hc : s ≤ (upperStages u : ℝ)) (hu : 0 ≤ u) :
    (𝔼 t, mass t * payment (stopped w p x r t) (extra t) (lost w p x r t) s u) ≤
      (𝔼 t, mass t) * (Sharp.charge w u : ℝ) :=
  (physical_search w p x r mass hn hm hx hr).sharp extra he hs hc hu

#print axioms stopped_charge
end
end Uniform2754.Calls.Wire
