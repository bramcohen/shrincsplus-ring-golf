import Uniform2754ChainRepairPhysicalChannels
/-!
The carrier mass table `W` as a closed form (danieljperry-c1, for the D1 carrier link).

`BinBound` (HighLoadCarrierSupply.lean:117, on `ClydeWallace22/uniform2754-d1high`) asks, at a
block date `d`, for a bound `B p σ` on `∑ b ∈ V, massOf (binBlock g d b)` over families `V` of
available bins with one census `p`, one shape `σ` and **pairwise distinct strips**.

The closed form comes from dropping the distinctness and the survivor split:

* `massOf (binBlock g d b) = rank · marker / scale` with `rank = rankMass d · ∏ runPart (run i)`,
  `marker = chargeList d mask row · ∏ usedPart …` and `scale = perm sizes · fresh!`
  (PhysicalBody.lean:31-35, PhysicalLane.lean:24-26).
* `rankMass` is an average of indicators, `chargeList` a product of `Record.cost`, `usedPart` a
  `markPart`, and `perm ≥ 1`: so `massOf b ≤ (∏ i, runPart (Y.run i)) / σ.fresh !`.  This is the
  one input I need from the carrier side, stated as `MassByRuns` in
  `Uniform2754HighCarrierW.md` (it is a statement about the carrier files, so it is not repeated
  here as a `Prop`).
* A lane carries a non-dark run exactly when its operation is `follows`, `leaves`, `joins` or
  `arrives` (`view`, PhysicalPoolView.lean:40; `runPart` is `1` on `dark`), i.e. exactly on the
  `σ.k` centered lanes and the `σ.fresh` new lanes, which are the two ribbons the strip records
  (`anon`, PhysicalAnonymous.lean:42).  Distinct strips give distinct ribbon pairs, so the sum is
  at most the sum over all run assignments to those lanes, stated as `RunsByStrips` in
  `Uniform2754HighCarrierW.md`.
* That sum factorizes: `startWeight ^ σ.k · freshWeight ^ σ.fresh`, where `startWeight` sums
  `runPart` over the runs whose operation starts the block and `freshWeight` over the fresh ones.

`startWeight = 1` and `freshWeight = 6` exactly (`weights`, by `decide`), so

    W n d p.load σ = 6 ^ σ.fresh / σ.fresh !    on the support, `0` off it,

independent of `n`, `d`, `p` and of `σ.k`.  `wMax`: `W ≤ 6^6/6! = 324/5` everywhere, the maximum
being at `σ.fresh = 5` and `6`.  The `BinBound` instance to prove per `(n, d)` pair is written out in `Uniform2754HighCarrierW.md`.

No `sorry`.  Nothing here imports or changes the carrier files.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
namespace Coins.Account
namespace CarrierW

open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Reentry (Run)

/-- The six counting fields of a block, the same type as `CarrierAccept.Shape`. -/
abbrev Shape := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The 24 valid runs (`Run.valid`, Alias29ContactsRun.lean:17). -/
def laneRuns : List Run :=
  [Run.dark, Run.initial 0, Run.initial 1, Run.initial 2, Run.initial 3, Run.initial 4, Run.joins 0 1, Run.joins 0 2, Run.joins 1 2, Run.joins 0 3, Run.joins 1 3, Run.joins 2 3, Run.joins 0 4, Run.joins 1 4, Run.joins 2 4, Run.joins 3 4, Run.visit 0, Run.visit 1, Run.visit 2, Run.visit 3, Run.send 0, Run.send 1, Run.send 2, Run.send 3]

/-- Every valid run is listed. -/
theorem laneRuns_cover (r : Run) (h : r.valid) : r ∈ laneRuns := by
  cases r with
  | dark => decide
  | initial j => change j ≤ 4 at h; interval_cases j <;> decide
  | joins i j =>
    change i < j ∧ j ≤ 4 at h
    obtain ⟨hi, hj⟩ := h
    interval_cases j <;> interval_cases i <;> decide
  | visit i => change i < 4 at h; interval_cases i <;> decide
  | send i => change i < 4 at h; interval_cases i <;> decide

/-- The operation of a lane carrying run `r` with no visits (`view`, PhysicalPoolView.lean:40). -/
def opOf (r : Run) : Operation :=
  if r = .dark then .idle
  else if (r.atSlot 0).central then
    (if (r.atSlot 3).live then .follows else .leaves)
  else (if (r.atSlot 3).live then .joins else .arrives)

/-- The runs whose operation starts the block, and the fresh ones (`startRuns_eq`). -/
def startRuns : List Run := [Run.initial 0, Run.initial 1, Run.initial 2, Run.initial 3, Run.initial 4]

def freshRuns : List Run :=
  [Run.joins 0 1, Run.joins 0 2, Run.joins 1 2, Run.joins 0 3, Run.joins 1 3, Run.joins 2 3,
   Run.joins 0 4, Run.joins 1 4, Run.joins 2 4, Run.joins 3 4,
   Run.visit 0, Run.visit 1, Run.visit 2, Run.visit 3,
   Run.send 0, Run.send 1, Run.send 2, Run.send 3]

theorem startRuns_eq : laneRuns.filter (fun r => (opOf r).starts) = startRuns := by decide

theorem freshRuns_eq : laneRuns.filter (fun r => (opOf r).fresh) = freshRuns := by decide

/-- `∑ runPart` over the runs that start the block (`Operation.starts`). -/
def startWeight : ℚ := (startRuns.map runPart).sum

/-- `∑ runPart` over the runs that are fresh in the block (`Operation.fresh`). -/
def freshWeight : ℚ := (freshRuns.map runPart).sum

theorem weights : startWeight = 1 ∧ freshWeight = 6 := by
  constructor <;>
    norm_num +decide [startWeight, freshWeight, startRuns, freshRuns, runPart, Run.first, Run.finalBit]

/-- **The closed form.**  `p` and `d` do not occur; `n` gates the support only. -/
def W (n _d pload : ℕ) (σ : Shape) : ℚ :=
  if pload ≤ n ∧ σ.2.2.1 ≤ σ.1 + σ.2.1 ∧ σ.2.2.2.2.1 ≤ σ.2.2.2.1 ∧ σ.2.2.2.2.2 ≤ σ.2.2.2.1 then
    startWeight ^ σ.1 * freshWeight ^ σ.2.1 / (σ.2.1).factorial
  else 0

theorem W_eq (n d : ℕ) (pload : ℕ) (σ : Shape)
    (hp : pload ≤ n) (h1 : σ.2.2.1 ≤ σ.1 + σ.2.1) (h2 : σ.2.2.2.2.1 ≤ σ.2.2.2.1)
    (h3 : σ.2.2.2.2.2 ≤ σ.2.2.2.1) :
    W n d pload σ = 6 ^ σ.2.1 / (σ.2.1).factorial := by
  unfold W
  rw [if_pos ⟨hp, h1, h2, h3⟩, weights.1, weights.2, one_pow, one_mul]

theorem W_nonneg (n d : ℕ) (pload : ℕ) (σ : Shape) : 0 ≤ W n d pload σ := by
  unfold W
  split_ifs with h
  · rw [weights.1, weights.2]; positivity
  · exact le_rfl

/-- `6 ^ f / f ! ≤ 324/5` for every `f`, with equality at `f = 5` and `f = 6`. -/
theorem sixFact (f : ℕ) : (6 : ℚ) ^ f / f.factorial ≤ 324 / 5 := by
  induction f with
  | zero => norm_num
  | succ g ih =>
    rcases Nat.lt_or_ge g 5 with h | h
    · interval_cases g <;> norm_num
    · have hg : (0 : ℚ) < (g.factorial : ℚ) := by positivity
      have hs : ((g + 1).factorial : ℚ) = (g + 1) * g.factorial := by
        rw [Nat.factorial_succ]; push_cast; ring
      have h6 : (6 : ℚ) ^ (g + 1) = 6 * 6 ^ g := by ring
      rw [h6, hs, div_le_iff₀ (by positivity)]
      have key : (6 : ℚ) ^ g / g.factorial ≤ 324 / 5 := ih
      rw [div_le_iff₀ hg] at key
      have hge : (6 : ℚ) ≤ (g : ℚ) + 1 := by
        have : (5 : ℚ) ≤ (g : ℚ) := by exact_mod_cast h
        linarith
      nlinarith [hg.le, pow_nonneg (by norm_num : (0:ℚ) ≤ 6) g]

theorem wMax (n d : ℕ) (pload : ℕ) (σ : Shape) : W n d pload σ ≤ 324 / 5 := by
  unfold W
  split_ifs with h
  · rw [weights.1, weights.2, one_pow, one_mul]; exact sixFact _
  · norm_num

#print axioms weights
#print axioms W_nonneg
#print axioms wMax

end CarrierW
end Coins.Account
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
