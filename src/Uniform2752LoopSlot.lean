import FreshRetry2752
import Uniform2752SearchJudge
import Uniform2752Loop2752

/-! Statement and proofs; built by the lead before landing.

How the conclusion of `Uniform2752.SearchJudge.search_link_judgeAll`
(`fail_prob ≤ (data l).share / 10000 / 2 ^ bits l`) supplies the `sumShare` term of
`Uniform2752.FreshRetry.ceiling` for one slot.

Shapes (all over `ℚ`, all non-strict):
* `Uniform2752.CarryPath.share i := ((data i).share / 10000 : ℚ) / 2 ^ bits i` (Uniform2752CarryTable),
  with `data = Uniform2752.CountScreen.data`, `bits = Uniform2753.CountScreen.Rates.bits`. This is
  syntactically the right-hand side of `search_link_judgeAll`, so the normalisations meet
  (`share_eq`, by `rfl`).
* `Uniform2752.FreshRetry.sumShare := share 0 + (share 1 + (share 2 + share 3))`: the sum over the
  FOUR layers `l < 4`, one `share` per layer. `FreshRetry.ceiling j := 1320465/10^11 * sumShare +
  j * (683/10^16)`; the factor `1320465/10^11` is the cap on the probability that a digest selects
  a place, and `j * (683/10^16)` the reuse term. `FreshRetry` consumes a `Visit` (the four rows of
  one fresh visit, failure probability `≤ sumShare` by `Visit.le`) and two digest caps; it does not
  consume any `LoopModel`.
* `search_link_judgeAll` is per layer `l` and per carry `c < newCT l`, with its own `fail_prob`.

So the shapes meet layer by layer; the sum over layers is `sum_fail_le` below. What is NOT proved
here, and is a named hypothesis:
* `OracleLemma l (c l) (f l)` at each of the four layers (`hO`), and `c l < newCT l` (`hc`);
* the bridge `hr : r ≤ acc * (f 0 + (f 1 + (f 2 + f 3))) + reuse` relating the slot's retry rate
  `r` to the four loop failure probabilities (the visit fails only if one of the four layer loops
  fails; this union over layers, and the independence of the visit from the digest that gives the
  product `acc * _`, are not derived here);
* the two caps `0 ≤ acc ≤ 1320465/10^11` and `reuse ≤ j * (683/10^16)`.
Under these, `slot_rate_sumShare` is the exact form `r ≤ acc * sumShare + reuse` and
`slot_rate_ceiling` gives `r ≤ ceiling j`. Real versions are provided for `pr`-valued rates.

Status of this route: it is a cross-check of the number `ceiling j`, not the consumed form. The
bridge `hr` is not going to be derived. What `FreshRetry.retry_le` (FreshRetry2752 70-76) consumes
is a covering by a four-row `Visit`, and `gives_up_joint_of_image_off` (Uniform2752GiveUpOff 20-52)
already yields `2^-395` from the three Off conditions; the rational route here only shows that the
`sumShare` term of the rate is the sum of the four `search_link_judgeAll` shares. -/

set_option autoImplicit false

namespace Uniform2752.LoopSlot

open Uniform2752.FreshRetry (sumShare ceiling sumShare_bounds)

/-- The per-layer share of `FreshRetry` is the right-hand side of `search_link_judgeAll`. -/
theorem share_eq (l : ℕ) :
    Uniform2752.CarryPath.share l =
      (((Uniform2752.CountScreen.data l).share / 10000 : ℚ) /
        2 ^ Uniform2753.CountScreen.Rates.bits l) := rfl

/-- `sumShare` unfolded to the four layers. -/
theorem sumShare_eq :
    sumShare = Uniform2752.CarryPath.share 0 + (Uniform2752.CarryPath.share 1 +
      (Uniform2752.CarryPath.share 2 + Uniform2752.CarryPath.share 3)) := rfl

/-- One layer: `search_link_judgeAll` gives the loop failure probability at most the layer's share. -/
theorem layer_le {l c : ℕ} (hl : l < 4) (hc : c < Uniform2752.CountScreen.newCT l) {f : ℚ}
    (hO : Uniform2752.Loop2752.OracleLemma l c f) :
    f ≤ Uniform2752.CarryPath.share l := by
  rw [share_eq]
  exact (Uniform2752.SearchJudge.search_link_judgeAll hl hc hO).2.2

/-- The four layers: the sum of the four loop failure probabilities is at most `sumShare`. -/
theorem sum_fail_le (f : ℕ → ℚ) (c : ℕ → ℕ)
    (hc : ∀ l, l < 4 → c l < Uniform2752.CountScreen.newCT l)
    (hO : ∀ l, l < 4 → Uniform2752.Loop2752.OracleLemma l (c l) (f l)) :
    f 0 + (f 1 + (f 2 + f 3)) ≤ sumShare := by
  rw [sumShare_eq]
  have h0 := layer_le (by decide : 0 < 4) (hc 0 (by decide)) (hO 0 (by decide))
  have h1 := layer_le (by decide : 1 < 4) (hc 1 (by decide)) (hO 1 (by decide))
  have h2 := layer_le (by decide : 2 < 4) (hc 2 (by decide)) (hO 2 (by decide))
  have h3 := layer_le (by decide : 3 < 4) (hc 3 (by decide)) (hO 3 (by decide))
  exact add_le_add h0 (add_le_add h1 (add_le_add h2 h3))

/-- The slot rate in the form `FreshRetry` uses: `r ≤ acc * sumShare + reuse`, from the bridge `hr`. -/
theorem slot_rate_sumShare (f : ℕ → ℚ) (c : ℕ → ℕ)
    (hc : ∀ l, l < 4 → c l < Uniform2752.CountScreen.newCT l)
    (hO : ∀ l, l < 4 → Uniform2752.Loop2752.OracleLemma l (c l) (f l))
    {r acc reuse : ℚ} (hacc : 0 ≤ acc)
    (hr : r ≤ acc * (f 0 + (f 1 + (f 2 + f 3))) + reuse) :
    r ≤ acc * sumShare + reuse :=
  hr.trans (add_le_add (mul_le_mul_of_nonneg_left (sum_fail_le f c hc hO) hacc) le_rfl)

/-- With the two digest caps, the slot rate is at most `ceiling j`. -/
theorem slot_rate_ceiling (f : ℕ → ℚ) (c : ℕ → ℕ)
    (hc : ∀ l, l < 4 → c l < Uniform2752.CountScreen.newCT l)
    (hO : ∀ l, l < 4 → Uniform2752.Loop2752.OracleLemma l (c l) (f l))
    {r acc reuse : ℚ} {j : ℕ} (hacc : 0 ≤ acc) (hcap : acc ≤ 1320465 / 10 ^ 11)
    (hreuse : reuse ≤ (j : ℚ) * (683 / 10 ^ 16))
    (hr : r ≤ acc * (f 0 + (f 1 + (f 2 + f 3))) + reuse) :
    r ≤ ceiling j := by
  refine (slot_rate_sumShare f c hc hO hacc hr).trans ?_
  unfold ceiling
  exact add_le_add (mul_le_mul_of_nonneg_right hcap sumShare_bounds.1) hreuse

/-- Real-valued form for `pr`-valued rates (casts of the rational data). -/
theorem slot_rate_ceiling_real (f : ℕ → ℚ) (c : ℕ → ℕ)
    (hc : ∀ l, l < 4 → c l < Uniform2752.CountScreen.newCT l)
    (hO : ∀ l, l < 4 → Uniform2752.Loop2752.OracleLemma l (c l) (f l))
    {r : ℝ} {acc reuse : ℚ} {j : ℕ} (hacc : 0 ≤ acc) (hcap : acc ≤ 1320465 / 10 ^ 11)
    (hreuse : reuse ≤ (j : ℚ) * (683 / 10 ^ 16))
    (hr : r ≤ ((acc * (f 0 + (f 1 + (f 2 + f 3))) + reuse : ℚ) : ℝ)) :
    r ≤ ((ceiling j : ℚ) : ℝ) := by
  have h : acc * (f 0 + (f 1 + (f 2 + f 3))) + reuse ≤ ceiling j :=
    slot_rate_ceiling (r := acc * (f 0 + (f 1 + (f 2 + f 3))) + reuse) f c hc hO hacc hcap hreuse
      (le_refl _)
  exact hr.trans (Rat.cast_le.mpr h)

#print axioms share_eq
#print axioms sumShare_eq
#print axioms layer_le
#print axioms sum_fail_le
#print axioms slot_rate_sumShare
#print axioms slot_rate_ceiling
#print axioms slot_rate_ceiling_real

end Uniform2752.LoopSlot
