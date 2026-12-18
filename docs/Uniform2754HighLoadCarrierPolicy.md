# The default high-load carrier policy in Lean

[Uniform2754HighLoadCarrierPolicy.lean](Uniform2754HighLoadCarrierPolicy.lean) turns the frozen `4fracoldskip` rule ([Uniform2754HighLoadPolicyDefault.md](Uniform2754HighLoadPolicyDefault.md)) into a concrete `Policies` value. It defines `defaultPolicy q`, `defaultBudget = 4` and the finish encoding. [Uniform2754HighLoadCarrierPolicyApply.lean](Uniform2754HighLoadCarrierPolicyApply.lean) instantiates `carrier_price'` at that policy. Any fixed policy gives a sound bound; this one follows the archived run.

## The rule

- **Penalty, as in the archived run.** The run wrote every slot at p = 3, 8 and 15. [pack_transfer.cpp](pack_transfer.cpp) (the `group` loop) then used one of them per suffix-certificate head count h; [Alias29FourWindow.md](Alias29FourWindow.md) states the same rule.
  - p = 3 for h ≤ 5
  - p = 8 for 6 ≤ h ≤ 12
  - p = 15 for h ≥ 13

  In Lean, h is the second argument of `Policies`, `demand (next lanes)`. `penaltyIdx` selects the group.
- **Decision.** Price four finishes (stop, greedy, fractional over 2 and over 3 owners) and continuing.
  - Among the finishes, stop beats frac2 beats frac3 on ties, and greedy replaces the winner only if strictly cheaper.
  - Continuing is chosen only if strictly cheaper than that finish.
  - The horizon is 4, and `skip` means there is no quarter pass.
- **Exact arithmetic.** The script's model price is recomputed with `fractions.Fraction`; .011 and .017 become 11/1000 and 17/1000. No float appears in the Lean.
- **Encoding.** `stop … = some l`, where `l` is the packet length of `legalPacket`:
  - stop is `0`
  - greedy is `1`
  - frac2 is `2`
  - frac3 is `3`
  - continue is `none`

  `stop_default_le` proves that every returned `l` is at most 3.
- **Offsets.**
  - Lean position `j` is script row `j−1`.
  - The script date is `t = s+d+1`.
  - The script `J` is `cut s d`.
  - The script horizon `L` is Lean `r`.
  - `dateClass` maps `t ≤ 34` to its quarter index `(t−1)%4`, `t = 35` to 4 and `t = 36` to 5. Within a class the rule does not depend on `t`.
- **Budget.** The carrier's `g` is the horizon `r` that `Leg.valid` passes to `strict` and `schema`. So `defaultBudget = 4`, the `4` of `4fracoldskip`.
- **Outside the table.** Lean `j = 0`, `r > 4` and `q` outside 29..77 all return `some 0` (stop).
  - Infeasible budgets (`q·capacity < g`) take the choice of the run before them. No trail reaches them.
  - The policy ignores `A.card`: the script's decision at a state does not depend on the owner count.

## The table

The table has 1,588 blocks, keyed by date class, penalty, row, horizon and a range of q, and 7,671 runs in g. Each run is stored as `start·8+code`.

It covers 6 date classes × 3 penalties × q from 29 to 77 × every row × L from 0 to 4 × g from 1 to 512: 15,551,424 states, 12,784,320 of them feasible. Each choice is piecewise constant in g, with at most 17 runs per cell. Consecutive loads with identical runs are merged.

`python -I Uniform2754HighLoadCarrierPolicy.py --check` regenerates the table from the self-contained exact model and compares it with the `.lean` text. The Lean file checks 11 sample states with `decide`.

## Where it differs from the archived float run

The exact rule and the float choices disagree at exactly 1,323 states. In every one the float run continued and the exact rule takes the greedy finish.

They form 9 points, each at L = 2, 3 and 4 and at every q from 29 to 77, all at p = 3:

| date class | script row (Lean j) | g |
|---|---|---|
| t ≡ 1 mod 4, t ≤ 34 (i = 1) | 2 (3) | 58 |
| i = 2 | 2 (3) | 58 |
| i = 3 | 2 (3) | 58 |
| i = 4 | 2 (3) | 58 |
| t = 35 | 2 (3) | 55 |
| t = 36 | 1 (2) | 108 |
| t = 36 | 1 (2) | 110 |
| t = 36 | 1 (2) | 112 |
| t = 36 | 1 (2) | 119 |

All 1,323 are exact ties, checked at all 49 loads: in exact arithmetic, the price of the greedy finish equals the price of continuing. The script keeps the finish on a tie. The float sum rounded continuing slightly below the finish, so the archived run continued.

The deviation is therefore confined to these 1,323 tie states. There the policy takes the finish, which costs exactly the same as continuing in the model price, not less.

## Build

The policy file builds against the real imports. It imports only `Uniform2754ChainRepairPhysicalAdaptive`, which provides `Policies`, `Menu`, `Policy` and `stop`.

- **Settings:** `maxRecDepth 10000`, and `maxHeartbeats` left at its default.
- **Result:** built in 0:36 wall time, peak RSS 7.68 GB, under a 12 GB cap.
- **Axioms:** `defaultPolicy_le` and `stop_default_le` use only `propext` and `Quot.sound`.

`Uniform2754HighLoadCarrierPolicyApply.lean` is **unbuilt here**: the `Uniform2754HighLoadCarrierTapeClose` olean exists only on the lead's host. Its proof is the direct application `carrier_price' k m hn h4 hs hB h26 wave S C acc pool defaultBudget (defaultPolicy q) W bound`, with the statement copied from `carrier_price'`.
