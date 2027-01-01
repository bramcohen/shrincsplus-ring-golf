import SignLogCapMomentAverage2752
import Uniform2752AskedReads

/-! # Signing trace setup and frozen-stopped law (`7.8.3`, `7.8.3.1–5`, `7.8.5.1`)

Formalizes `docs/reduction/SignerCensusEstimates2752.md` §"Count at the first scan (7.8.3)" and
§"Trace and remaining scans":
* `listBlocks` and `compBlocks_eq_listBlocks`: the compression block count of any
  `OracleComp HashSpec α` equals the sum of `Query.blocks` over its ordered call list `calls h p`
  (counting repeated calls on every occurrence).
* `setupTrace_of_cuts`: constructs `Price.SetupTrace` on `Sample D` from the hit/miss startup
  bounds (`≤ treeCost + 1` on hit, `≤ treeCost` on miss), initial level (`none` or `some 0`),
  moving scan guard `i + 2^21 * j.val < 2^25` (which forces `live (2^25) = none`), and terminal
  compression dominance.
* `frozen_of_stopped` (`7.8.5.1`): freezing both `fee` and `live = none` after stopping keeps
  `quote p t (i + 1) x = quote p t i x` (discharging `StageLaws.frozen`).
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open Uniform2752.Asked (calls)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! ## 1. Compression blocks of an ordered query list (`7.8.3.1`) -/

/-- Total SHA-256 compression blocks of an ordered query list, counting repeats. -/
def listBlocks (qs : List Query) : ℕ :=
  (qs.map Query.blocks).sum

@[simp] theorem listBlocks_nil : listBlocks [] = 0 := rfl

@[simp] theorem listBlocks_cons (q : Query) (qs : List Query) :
    listBlocks (q :: qs) = q.blocks + listBlocks qs := rfl

theorem listBlocks_append (xs ys : List Query) :
    listBlocks (xs ++ ys) = listBlocks xs + listBlocks ys := by
  simp only [listBlocks, List.map_append, List.sum_append]

/-- `compBlocks h p` equals `listBlocks (calls h p)` by structural induction on `p`. -/
theorem compBlocks_eq_listBlocks (h : Hash) {α : Type} (p : OracleComp HashSpec α) :
    compBlocks h p = listBlocks (calls h p) := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change q.blocks + compBlocks h (k (h q)) = q.blocks + listBlocks (calls h (k (h q)))
    rw [ih (h q)]

/-! ## 2. `SetupTrace` from installed trace cuts (`7.8.3.1–5`) -/

/-- Constructs `SetupTrace` at the actual trace from hit/miss startup bounds, initial level,
moving scan guard (`i + 2^21 * j.val < 2^25`), and terminal dominance (`7.8.3`). -/
theorem setupTrace_of_cuts {A : Type} {signer : Submission} {sk : SecretKey}
    {d : Keygen.Plan A} {D : Finset Query} (t : Trace (Sample D))
    (hit : Sample D → Prop)
    (h_hit : ∀ x, hit x → t.fee 0 x ≤ treeCost d sk x + 1)
    (h_miss : ∀ x, ¬ hit x → t.fee 0 x ≤ treeCost d sk x)
    (h_init : ∀ x, t.live 0 x = none ∨ t.live 0 x = some 0)
    (h_guard : ∀ i x j, t.live i x = some j → i + 2^21 * j.val < 2^25)
    (h_dom : ∀ x, actual signer sk x ≤ t.fee (2^25) x) :
    SetupTrace signer sk d t where
  setup x := by
    by_cases hx : hit x
    · exact h_hit x hx
    · exact (h_miss x hx).trans (Nat.le_succ _)
  initial := h_init
  terminal x := by
    cases h : t.live (2^25) x with
    | none => rfl
    | some j =>
      have hg := h_guard (2^25) x j h
      omega
  dominates := h_dom

/-! ## 3. Frozen quote on stopped paths (`7.8.5.1`) -/

/-- Freezing both `fee` and `live = none` after stopping preserves `quote` (`7.8.5.1`). -/
theorem frozen_of_stopped {X : Type} (p : Sheet) (t : Trace X)
    (h_freeze : ∀ i, i < 2^25 → ∀ x, t.live i x = none →
      t.fee (i + 1) x = t.fee i x ∧ t.live (i + 1) x = none) :
    ∀ i, i < 2^25 → ∀ x, t.live i x = none → quote p t (i + 1) x ≤ quote p t i x := by
  intro i hi x hnone
  obtain ⟨hfee, hlive⟩ := h_freeze i hi x hnone
  unfold quote spent
  rw [hfee, hlive, hnone]
  exact le_rfl

#print axioms listBlocks_append
#print axioms compBlocks_eq_listBlocks
#print axioms setupTrace_of_cuts
#print axioms frozen_of_stopped

end
end Alias29.U2752.LogCap.Price
