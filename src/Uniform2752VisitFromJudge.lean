import FreshRetry2752
import Uniform2752LoopSlot

/-! Statement and proofs; built by the lead before landing.

What `judgeAll` and the four `LoopModel` layers give a FreshRetry `Visit` for the 2,752 loop.

`Uniform2752.FreshRetry.Visit Ω` has the fields `row : (i : Fin 4) → Row Ω i`, `first`, `lower`.
Each `Row` carries a prefix type, a split `Ω ≃ Prefix × Table size`, a state type, an address
embedding, a policy, an initial state and a shortage event. `retry_le` needs, at each fresh digest
and place, `∃ v : Visit Ω, ∀ ω, failed a s ω → v.fails ω`.

| field                              | filled? | from / why not |
| ---------------------------------- | ------- | -------------- |
| `Row.Prefix`, `finite`, `inhabited`, `size`, `split` | no | sample-space data of the visit (digest-side prefix and fresh table). `judgeAll`, `LoopModel` and `search_link_judgeAll` speak about one random-oracle loop with a rational `fail_prob`, not about a sample space `Ω` or a table. |
| `Row.State`, `address`, `policy`, `init` | no | the carry-path scan of the address plan; `judgeAll` only decides which answers are accepted or refused (`decoderLink`, `rankLink`), it does not build a `Policy`. |
| `Row.short`                         | no | a shortage event on `Ω`; no link from `fail_prob` to an event of `Ω`. |
| `first : pr (row 0).short ≤ loss 0` | no | owner shortage and collision (`owner_loss`), outside the loop; the loop `LoopModel` already includes `loss l` in its `miss_le`, but only as a number. |
| `lower j : Cover j (row j.succ).short` | no | lower-tree shortage certificates (`CoverPlug`), not derived from the judge. |
| `Row.le` shares `share i`           | replaced | `layer_le` (`LoopSlot`): `OracleLemma l c f -> f <= share l` for `l < 4`, `c < newCT l`, from `search_link_judgeAll`. Gives the same number `share i` as `Row.le`, by a different route (the oracle model instead of the carry path). |
| `Visit.fails` union and `Visit.le`  | replaced | `LayerEvents.le` below: four events with `pr (ev l) <= share l` give `pr (fails) <= sumShare` (union bound, as `Visit.le`). |
| `fresh` of `retry_le`               | replaced | `retry_le_of_layers`: `fresh` with `Visit` replaced by `LayerEvents`; same conclusion `pr retry <= ceiling j`. |
| `gives_up_joint_of_image_off`       | not touched | already gives 2^-395 from `FootAvoidsFailedOff`, `FootMissesSeedOff`, `RowsCoverOff`; the repair of those is on paper. |

The carry is quantified. `OracleLemma l c f` fixes one carry `c`; the real carry of layer `l` is
random. The form used here is `∀ c, c < newCT l -> OracleLemma l c (f l c)` (`LoopFamily`), from
which `loop_le` gives `f l c <= share l` for EVERY carry, a bound uniform in `c`. The visit then
needs the row weights: the law `weight l c` of the carry on the visit's sample space, nonnegative
and summing to 1 over `c < newCT l` (`LayerEvents.w_sum`); `mix_le` shows that the weighted sum
`sum_c weight l c * f l c` is at most `share l`. The field `LayerEvents.pr_le`, that the failure
event `ev l` has probability at most that weighted sum, is the part not proved: it says the visit's
layer-`l` failure is the loop failure conditioned on the carry, with the carry law `weight`. It is
a hypothesis, not derived from `judgeAll`. -/

set_option autoImplicit false

namespace Uniform2752.VisitFromJudge

open Finset BigOperators ShrincsGolfCandidate.Match
open Uniform2752.FreshRetry (sumShare ceiling sumShare_bounds)

/-- The carry-quantified family: the oracle lemma at every layer `l < 4` and every carry
`c < newCT l`, with a loop failure probability `f l c` that may depend on the carry. -/
def LoopFamily (f : ℕ → ℕ → ℚ) : Prop :=
  ∀ l : ℕ, l < 4 → ∀ c : ℕ, c < Uniform2752.CountScreen.newCT l →
    Uniform2752.Loop2752.OracleLemma l c (f l c)

/-- Uniform in the carry: every loop failure probability is at most the layer share. -/
theorem loop_le {f : ℕ → ℕ → ℚ} (h : LoopFamily f) {l c : ℕ} (hl : l < 4)
    (hc : c < Uniform2752.CountScreen.newCT l) :
    f l c ≤ Uniform2752.CarryPath.share l :=
  Uniform2752.LoopSlot.layer_le hl hc (h l hl c hc)

/-- A carry law `w` (nonnegative, total mass 1 on `c < N`) averages the uniform bound. -/
theorem mix_le (N : ℕ) (w g : ℕ → ℚ) (bound : ℚ)
    (hw : ∑ c ∈ range N, w c = 1) (hw0 : ∀ c, 0 ≤ w c)
    (hg : ∀ c, c < N → g c ≤ bound) :
    ∑ c ∈ range N, w c * g c ≤ bound := by
  calc ∑ c ∈ range N, w c * g c ≤ ∑ c ∈ range N, w c * bound :=
        Finset.sum_le_sum fun c hc =>
          mul_le_mul_of_nonneg_left (hg c (Finset.mem_range.mp hc)) (hw0 c)
    _ = bound := by rw [← Finset.sum_mul, hw, one_mul]

/-- Four layer-failure events on a visit sample space, with the carry law of each layer.
`pr_le` is the one unproved field: the event is the loop failure averaged over the carry. -/
structure LayerEvents (Ω : Type) [Fintype Ω] where
  ev : ℕ → Ω → Prop
  weight : ℕ → ℕ → ℚ
  loopFail : ℕ → ℕ → ℚ
  w_nonneg : ∀ l c, 0 ≤ weight l c
  w_sum : ∀ l, l < 4 → ∑ c ∈ range (Uniform2752.CountScreen.newCT l), weight l c = 1
  oracle : LoopFamily loopFail
  pr_le : ∀ l, l < 4 → pr (ev l) ≤
    ((∑ c ∈ range (Uniform2752.CountScreen.newCT l), weight l c * loopFail l c : ℚ) : ℝ)

variable {Ω : Type} [Fintype Ω]

def LayerEvents.fails (L : LayerEvents Ω) (ω : Ω) : Prop :=
  L.ev 0 ω ∨ L.ev 1 ω ∨ L.ev 2 ω ∨ L.ev 3 ω

theorem LayerEvents.layer_le (L : LayerEvents Ω) {l : ℕ} (hl : l < 4) :
    pr (L.ev l) ≤ (Uniform2752.CarryPath.share l : ℝ) :=
  (L.pr_le l hl).trans (Rat.cast_le.mpr
    (mix_le _ (L.weight l) (L.loopFail l) _ (L.w_sum l hl) (L.w_nonneg l)
      fun _ hc => loop_le L.oracle hl hc))

/-- The union bound over the four layers, as `Visit.le`. -/
theorem LayerEvents.le (L : LayerEvents Ω) : pr L.fails ≤ (sumShare : ℝ) := by
  have h0 := L.layer_le (by decide : 0 < 4)
  have h1 := L.layer_le (by decide : 1 < 4)
  have h2 := L.layer_le (by decide : 2 < 4)
  have h3 := L.layer_le (by decide : 3 < 4)
  rw [Uniform2752.LoopSlot.sumShare_eq]
  push_cast
  refine (pr_or _ _).trans (add_le_add h0 ?_)
  refine (pr_or _ _).trans (add_le_add h1 ?_)
  exact (pr_or _ _).trans (add_le_add h2 h3)

section Retry
variable {Pl : Type} (S : BitVec 256 → Option Pl) (used : Pl → Prop)
variable [Nonempty Ω]
  (failed : BitVec 256 → Pl → Ω → Prop)

/-- `average_le` with the `Visit` replaced by `LayerEvents`. -/
theorem average_le_of_layers
    (fresh : ∀ a s, S a = some s → ¬used s →
      ∃ L : LayerEvents Ω, ∀ ω, failed a s ω → L.fails ω) :
    pr (Uniform2752.FreshRetry.retry S failed) ≤
      pr (fun a => ∃ s, S a = some s) * (sumShare : ℝ) +
      pr (fun a => ∃ s, S a = some s ∧ used s) := by
  classical
  have pos : (0 : ℝ) ≤ sumShare := Rat.cast_nonneg.mpr sumShare_bounds.1
  unfold pr
  rw [ex_prod, expect_mul, ← expect_add_distrib]
  refine ex_le_ex fun a => ?_
  change pr (fun ω => Uniform2752.FreshRetry.retry S failed (a, ω)) ≤ _
  by_cases h : ∃ s, S a = some s ∧ used s
  · rw [if_pos h]
    obtain ⟨s, e, _⟩ := h
    rw [if_pos (show ∃ s, S a = some s from ⟨s, e⟩), one_mul]
    exact le_add_of_nonneg_of_le pos (pr_le_one _)
  rw [if_neg h, add_zero]
  by_cases hs : ∃ s, S a = some s
  · rw [if_pos hs, one_mul]
    obtain ⟨s, e⟩ := hs
    obtain ⟨L, cover⟩ := fresh a s e (fun u => h ⟨s, e, u⟩)
    refine (pr_mono ?_).trans L.le
    rintro ω ⟨t, ht, f⟩
    have eq : t = s := Option.some.inj (ht.symm.trans e)
    subst t
    exact cover ω f
  · rw [if_neg hs, zero_mul]
    have none (ω : Ω) : ¬Uniform2752.FreshRetry.retry S failed (a, ω) :=
      fun ⟨s, e, _⟩ => hs ⟨s, e⟩
    simp [pr, none]

/-- `retry_le` with `LayerEvents` in place of `Visit`: `pr retry <= ceiling j`. -/
theorem retry_le_of_layers {j : ℕ} [Nonempty Ω]
    (accepted : pr (fun a => ∃ s, S a = some s) ≤ ((1320465/10^11 : ℚ) : ℝ))
    (reuse : pr (fun a => ∃ s, S a = some s ∧ used s) ≤
      ((j * (683/10^16) : ℚ) : ℝ))
    (fresh : ∀ a s, S a = some s → ¬used s →
      ∃ L : LayerEvents Ω, ∀ ω, failed a s ω → L.fails ω) :
    pr (Uniform2752.FreshRetry.retry S failed) ≤ (ceiling j : ℝ) := by
  refine (average_le_of_layers S used failed fresh).trans ?_
  rw [Uniform2752.FreshRetry.ceiling, Rat.cast_add, Rat.cast_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right accepted
    (Rat.cast_nonneg.mpr sumShare_bounds.1)) reuse
end Retry

#print axioms loop_le
#print axioms mix_le
#print axioms LayerEvents.layer_le
#print axioms LayerEvents.le
#print axioms average_le_of_layers
#print axioms retry_le_of_layers

end Uniform2752.VisitFromJudge
