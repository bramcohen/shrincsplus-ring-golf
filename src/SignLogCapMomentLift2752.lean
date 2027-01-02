import SignLogCapMomentStageLaws2752
import SignAdaptiveMoment

/-! # Per-message `Sample D` trace lift (M-1) and adaptive signing bridge (M-2)

* **M-1**: `traceOfMsg`, `weight_traceOfMsg`, `part_traceOfMsg`, `stageLaws_traceOfMsg`,
  `replay_traceOfMsg`, `ownerCost_traceOfMsg` lift per-message `StageLaws`, `Replay`, and
  `OwnerCost` on `D → BitVec 256` to `Sample D = Message × (D → BitVec 256)` by averaging
  over `m : Message`.
* **M-2**: `sign_price_le_2_16` bridges `AverageSign (fun m => s.run .sign (sk, m))` to the
  adaptive signing bound `(𝔼 m, s.signPrice sk m) ≤ (2 : ℝ)^16` required by
  `images2752_compressionBudgets_iff`, using existing `main` theorems
  `Submission.signMoment_le_direct`, `AverageSign.direct`, `Submission.signMoment_adaptive`,
  and `price_le_iff`.
* `sign_price_of_msg_traces` wires `traceOfMsg`, `average`, and `sign_price_le_2_16` together.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-! ## 1. Per-message averaging lift to `Sample D` (M-1) -/

/-- Lift a family of per-message traces on `D → BitVec 256` to a single trace on
`Sample D = Message × (D → BitVec 256)`, averaging `inner` over `m : Message`. -/
def traceOfMsg {D : Finset Query} (t : Message → Trace (D → BitVec 256)) :
    Trace (Sample D) where
  fee i x := (t x.1).fee i x.2
  live i x := (t x.1).live i x.2
  kind i x := (t x.1).kind i x.2
  inner i j s := 𝔼 m : Message, (t m).inner i j s

theorem weight_traceOfMsg {D : Finset Query} (t : Message → Trace (D → BitVec 256))
    (i : ℕ) (j : Level) :
    weight (traceOfMsg t) i j = 𝔼 m : Message, weight (t m) i j := by
  unfold weight traceOfMsg
  rw [← Finset.univ_product_univ, Finset.expect_product]
  rfl

theorem part_traceOfMsg {D : Finset Query} (p : Sheet)
    (t : Message → Trace (D → BitVec 256)) (i : ℕ) (j : Level) (k : Kind) :
    part p (traceOfMsg t) i j k = 𝔼 m : Message, part p (t m) i j k := by
  unfold part traceOfMsg
  rw [← Finset.univ_product_univ, Finset.expect_product]
  rfl

theorem stageLaws_traceOfMsg {D : Finset Query} (p : Sheet)
    (t : Message → Trace (D → BitVec 256)) (h : ∀ m, StageLaws p (t m)) :
    StageLaws p (traceOfMsg t) where
  frozen i hi x hnone := (h x.1).frozen i hi x.2 hnone
  skip i hi j := by
    rw [part_traceOfMsg, weight_traceOfMsg, Finset.expect_mul]
    exact Finset.expect_le_expect fun m _ => (h m).skip i hi j
  ht0 i hi j := by
    change (𝔼 m : Message, (t m).inner i j 1) ≤
      p.gain 0 * (𝔼 m : Message, (t m).inner i j 0) + weight (traceOfMsg t) i j * p.loss 0 j
    rw [weight_traceOfMsg, Finset.mul_expect, Finset.expect_mul, ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun m _ => (h m).ht0 i hi j
  ht1 i hi j := by
    change (𝔼 m : Message, (t m).inner i j 2) ≤
      p.gain 1 * (𝔼 m : Message, (t m).inner i j 1) + weight (traceOfMsg t) i j * p.loss 1 j
    rw [weight_traceOfMsg, Finset.mul_expect, Finset.expect_mul, ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun m _ => (h m).ht1 i hi j
  ht2 i hi j := by
    change part p (traceOfMsg t) i j .fresh ≤
      p.gain 2 * (𝔼 m : Message, (t m).inner i j 2) + weight (traceOfMsg t) i j * p.loss 2 j
    rw [part_traceOfMsg, weight_traceOfMsg, Finset.mul_expect, Finset.expect_mul,
      ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun m _ => (h m).ht2 i hi j

theorem replay_traceOfMsg {D : Finset Query} (p : Sheet)
    (t : Message → Trace (D → BitVec 256)) (h : ∀ m, Replay p (t m)) :
    Replay p (traceOfMsg t) := by
  intro i hi j
  rw [part_traceOfMsg, weight_traceOfMsg, Finset.expect_mul]
  exact Finset.expect_le_expect fun m _ => h m i hi j

theorem ownerCost_traceOfMsg {D : Finset Query} (p : Sheet)
    (t : Message → Trace (D → BitVec 256)) (h : ∀ m, OwnerCost p (t m)) :
    OwnerCost p (traceOfMsg t) := by
  intro i hi j
  change (𝔼 m : Message, (t m).inner i j 0) ≤ weight (traceOfMsg t) i j * p.owner j
  rw [weight_traceOfMsg, Finset.expect_mul]
  exact Finset.expect_le_expect fun m _ => h m i hi j

/-! ## 2. Adaptive signing bridge from `AverageSign` (M-2) -/

/-- Bridges `AverageSign` (fresh-oracle signing) to the adaptive signing price bound
`(𝔼 m, s.signPrice sk m) ≤ (2 : ℝ)^16` required by `images2752_compressionBudgets_iff`,
using `Submission.signMoment_le_direct`, `AverageSign.direct`, `Submission.signMoment_adaptive`,
and `price_le_iff`. -/
theorem sign_price_le_2_16 (s : Submission) (sk : SecretKey)
    (model : AverageSign (fun m => s.run .sign (sk, m))) :
    (𝔼 m, s.signPrice sk m) ≤ (2 : ℝ) ^ 16 := by
  have h := (s.signMoment_le_direct sk).trans model.direct
  rw [s.signMoment_adaptive sk, price_le_iff] at h
  exact h

/-- End-to-end `CERT.3.2.ASM` assembly: combines `traceOfMsg`, `average`, and
`sign_price_le_2_16` to discharge `(𝔼 m, signer.signPrice sk m) ≤ (2 : ℝ)^16`. -/
theorem sign_price_of_msg_traces {A : Type} {s signer : Submission}
    {b : Keygen.Budget} {d : Keygen.Plan A} {sk : SecretKey} {D : Finset Query}
    (p : Sheet) (t : Message → Trace (D → BitVec 256))
    (path : Keygen.Local s b d sk) (fit : b.bound < CYCLE_LIMIT)
    (cover : footprint (liftM (d.tree sk) : OracleComp World _) ⊆ D)
    (key : s.budgetMoment sk .keygen BUDGET_KEYGEN ≤
      (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER)
    (covers : ∀ m, footprint (liftM (signer.run .sign (sk, m)) : OracleComp World _) ⊆ D)
    (setup : SetupTrace signer sk d (traceOfMsg t))
    (laws : ∀ m, StageLaws p (t m))
    (replay : ∀ m, Replay p (t m))
    (owner : ∀ m, OwnerCost p (t m)) :
    (𝔼 m, signer.signPrice sk m) ≤ (2 : ℝ) ^ 16 :=
  sign_price_le_2_16 signer sk
    (average p (traceOfMsg t) path fit cover key covers setup
      (stageLaws_traceOfMsg p t laws)
      (replay_traceOfMsg p t replay)
      (ownerCost_traceOfMsg p t owner))

#print axioms weight_traceOfMsg
#print axioms part_traceOfMsg
#print axioms stageLaws_traceOfMsg
#print axioms replay_traceOfMsg
#print axioms ownerCost_traceOfMsg
#print axioms sign_price_le_2_16
#print axioms sign_price_of_msg_traces

end
end Alias29.U2752.LogCap.Price
