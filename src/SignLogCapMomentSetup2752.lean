import SignLogCapMomentAverage2752
import Uniform2752AskedReads
import Top2752Blocks

/-! # Signing trace setup and frozen-stopped law (`7.8.3`, `7.8.3.1–4`, `7.8.5.1`)

Formalizes `docs/reduction/SignerCensusEstimates2752.md` §"Count at the first scan (7.8.3)" and
§"Trace and remaining scans":
* `listBlocks` and `compBlocks_eq_listBlocks` (`7.8.3.1`): `compBlocks h p = listBlocks (calls h p)`.
* `root_blocks_eq_listBlocks` (`7.8.3.1`): combines `Top.root_blocks` (`Top2752Blocks`) with
  `compBlocks_eq_listBlocks` to identify `compBlocks h (Top.root Top.scanFull sk) =
  380723 + listBlocks (calls h (Top.fullPass (Top.triples (evalWithAnswerFn h (Top.leaves sk)))))`.
* `setup_of_builder_scan` (`7.8.3.1–2`): proves `fee0 ≤ compBlocks h (Top.root Top.scanFull sk) + 1`
  from the builder block count (`380723`, from `SignLogHT3Builder2752`), the scan call list
  comparison (`7.8.3.1.1` / `7.8.3.2.1`), and the `≤ 1` (hit) / `0` (miss) exit charge.
* `terminal_of_guard` (`7.8.3.4`): proves `t.live (2^25) x = none` from the moving scan guard
  `i + 2^21 * j.val < 2^25`.
* `segmentFee`, `segmentLive`, `frozen_of_segments` (`7.8.5.1`): constructs the cumulative fee
  and live-status sequence that freezes automatically on `none`, proving `StageLaws.frozen`
  without any extra hypothesis.

Separate census rows still supplying inputs to `SetupTrace`:
* `7.8.3.1.1` & `7.8.3.2.1`: physical HT3 execution comparison with `fullPass` on hit and miss.
* `7.8.3.5`: terminal dominance `actual signer sk x ≤ t.fee (2^25) x` from the full terminating
  trace (`7.7`).
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open Uniform2752.Asked (calls)
open Alias29.U2752.Top (root scanFull fullPass triples leaves root_blocks scanBlocks)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! ## 1. Compression blocks of an ordered query list and `Top.root` (`7.8.3.1–2`) -/

/-- Total SHA-256 compression blocks of an ordered query list, counting repeats. -/
def listBlocks (qs : List Query) : ℕ :=
  (qs.map Query.blocks).sum

@[simp] theorem listBlocks_nil : listBlocks [] = 0 := rfl

@[simp] theorem listBlocks_cons (q : Query) (qs : List Query) :
    listBlocks (q :: qs) = q.blocks + listBlocks qs := rfl

theorem listBlocks_append (xs ys : List Query) :
    listBlocks (xs ++ ys) = listBlocks xs + listBlocks ys := by
  simp only [listBlocks, List.map_append, List.sum_append]

/-- `compBlocks h p` equals `listBlocks (calls h p)` by structural induction on `p` (`7.8.3.1`). -/
theorem compBlocks_eq_listBlocks (h : Hash) {α : Type} (p : OracleComp HashSpec α) :
    compBlocks h p = listBlocks (calls h p) := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change q.blocks + compBlocks h (k (h q)) = q.blocks + listBlocks (calls h (k (h q)))
    rw [ih (h q)]

/-- `compBlocks h (root scanFull sk)` equals `380723` plus the block sum of `calls h (fullPass …)`
(`7.8.3.1`, using `Top.root_blocks`). -/
theorem root_blocks_eq_listBlocks (h : Hash) (sk : SecretKey) :
    compBlocks h (root scanFull sk) =
      380723 + listBlocks (calls h (fullPass (triples (evalWithAnswerFn h (leaves sk))))) := by
  rw [root_blocks, scanBlocks]
  exact congrArg (380723 + ·) (compBlocks_eq_listBlocks h _)

/-- Proves the startup block bound `fee0 ≤ compBlocks h (root scanFull sk) + 1` from the
builder charge (`380723`), the `fullPass` call-list comparison (`7.8.3.1.1` / `7.8.3.2.1`),
and the `≤ 1` (hit) / `0` (miss) exit charge (`7.8.3.1–2`). -/
theorem setup_of_builder_scan (h : Hash) (sk : SecretKey)
    (builderBlocks exitBlocks : ℕ) (scanQs : List Query)
    (hbuilder : builderBlocks ≤ 380723)
    (hscan : scanQs = calls h (fullPass (triples (evalWithAnswerFn h (leaves sk)))))
    (hexit : exitBlocks ≤ 1) :
    builderBlocks + listBlocks scanQs + exitBlocks ≤ compBlocks h (root scanFull sk) + 1 := by
  rw [root_blocks_eq_listBlocks, hscan]
  omega

/-! ## 2. Moving scan guard forces termination at `2^25` (`7.8.3.4`) -/

/-- Any live-status function respecting the moving scan guard `i + 2^21 * j.val < 2^25` is
terminated (`none`) at cut `2^25` (`7.8.3.4`). -/
theorem terminal_of_guard {X : Type} (live : ℕ → X → Option Level)
    (h_guard : ∀ i x j, live i x = some j → i + 2^21 * j.val < 2^25) (x : X) :
    live (2^25) x = none := by
  cases h : live (2^25) x with
  | none => rfl
  | some j =>
    have hg := h_guard (2^25) x j h
    omega

/-! ## 3. Cumulative segment trace that freezes on `none` (`7.8.5.1`) -/

/-- Cumulative fee constructed from initial fee `fee0` and per-scan step fees `stepFee`,
automatically freezing whenever `live i x = none`. -/
def segmentFee {X : Type} (fee0 : X → ℕ) (stepFee : ℕ → X → ℕ)
    (live : ℕ → X → Option Level) : ℕ → X → ℕ
  | 0, x => fee0 x
  | i + 1, x =>
    match live i x with
    | none => segmentFee fee0 stepFee live i x
    | some _ => segmentFee fee0 stepFee live i x + stepFee i x

/-- Live-status sequence that stays `none` once stopped (`7.8.5.1`). -/
def segmentLive {X : Type} (live0 : X → Option Level)
    (nextLive : ℕ → X → Level → Option Level) : ℕ → X → Option Level
  | 0, x => live0 x
  | i + 1, x =>
    match segmentLive live0 nextLive i x with
    | none => none
    | some j => nextLive i x j

/-- A `Trace` built from `segmentFee` and `segmentLive` automatically satisfies `StageLaws.frozen`
with no extra hypothesis (`7.8.5.1`). -/
theorem frozen_of_segments {X : Type} (p : Sheet)
    (fee0 : X → ℕ) (stepFee : ℕ → X → ℕ)
    (live0 : X → Option Level) (nextLive : ℕ → X → Level → Option Level)
    (kind : ℕ → X → Kind) (inner : ℕ → Level → Fin 3 → ℝ)
    (i : ℕ) (x : X)
    (hnone : segmentLive live0 nextLive i x = none) :
    let t : Trace X :=
      ⟨segmentFee fee0 stepFee (segmentLive live0 nextLive),
       segmentLive live0 nextLive, kind, inner⟩
    quote p t (i + 1) x ≤ quote p t i x := by
  dsimp only [quote, spent, segmentFee, segmentLive]
  rw [hnone]
  exact le_rfl

/-- Assembles `SetupTrace signer sk d t` on `Sample D` for the segment trace
`t := ⟨segmentFee fee0 stepFee (segmentLive live0 nextLive), segmentLive live0 nextLive, kind, inner⟩`,
combining `setup_of_builder_scan` (`7.8.3.1–2`), initial status (`7.8.3.3`), `terminal_of_guard`
(`7.8.3.4`), and terminal dominance (`7.8.3.5`). -/
theorem setupTrace_of_segments {A : Type} {signer : Submission} {sk : SecretKey}
    {d : Keygen.Plan A} {D : Finset Query}
    (fee0 : Sample D → ℕ) (stepFee : ℕ → Sample D → ℕ)
    (live0 : Sample D → Option Level) (nextLive : ℕ → Sample D → Level → Option Level)
    (kind : ℕ → Sample D → Kind) (inner : ℕ → Level → Fin 3 → ℝ)
    (hmodel : ∀ x : Sample D,
      compBlocks (extend D ∅ x.2) (root scanFull sk) = treeCost d sk x)
    (builderBlocks exitBlocks : Sample D → ℕ) (scanQs : Sample D → List Query)
    (hfee0 : ∀ x, fee0 x ≤ builderBlocks x + listBlocks (scanQs x) + exitBlocks x)
    (hbuilder : ∀ x, builderBlocks x ≤ 380723)
    (hscan : ∀ x, scanQs x = calls (extend D ∅ x.2)
      (fullPass (triples (evalWithAnswerFn (extend D ∅ x.2) (leaves sk)))))
    (hexit : ∀ x, exitBlocks x ≤ 1)
    (hinit : ∀ x, live0 x = none ∨ live0 x = some 0)
    (hguard : ∀ i x j, segmentLive live0 nextLive i x = some j → i + 2^21 * j.val < 2^25)
    (hdom : ∀ x, actual signer sk x ≤
      segmentFee fee0 stepFee (segmentLive live0 nextLive) (2^25) x) :
    SetupTrace signer sk d
      ⟨segmentFee fee0 stepFee (segmentLive live0 nextLive),
       segmentLive live0 nextLive, kind, inner⟩ where
  setup x := by
    change fee0 x ≤ treeCost d sk x + 1
    rw [← hmodel x]
    exact (hfee0 x).trans (setup_of_builder_scan (extend D ∅ x.2) sk
      (builderBlocks x) (exitBlocks x) (scanQs x) (hbuilder x) (hscan x) (hexit x))
  initial := hinit
  terminal := terminal_of_guard (segmentLive live0 nextLive) hguard
  dominates := hdom

#print axioms listBlocks_append
#print axioms compBlocks_eq_listBlocks
#print axioms root_blocks_eq_listBlocks
#print axioms setup_of_builder_scan
#print axioms terminal_of_guard
#print axioms frozen_of_segments
#print axioms setupTrace_of_segments

end
end Alias29.U2752.LogCap.Price
