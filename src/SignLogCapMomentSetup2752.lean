import SignLogCapMoment2752
import Uniform2752AskedReads
import Top2752Blocks

namespace Alias29.U2752.LogCap.Price
set_option maxHeartbeats 2000000

section
open ShrincsGolf Alias29.Contest
open scoped BigOperators
noncomputable section

abbrev Level := Fin 15


structure Sheet where
  value : Level → ℝ
  skip : Level → ℝ
  shared : Level → ℝ
  owner : Level → ℝ
  gain : Fin 3 → ℝ
  loss : Fin 3 → Level → ℝ
  nonneg : ∀ k, 0 ≤ gain k
  start : value 0 ≤ 20324
  step : ∀ j, skip j + shared j +
    (gain 2 * (gain 1 * (gain 0 * owner j + loss 0 j) + loss 1 j) + loss 2 j) ≤ value j

inductive Kind
  | skip | shared | fresh
  deriving DecidableEq

structure Trace (X : Type) where
  fee : ℕ → X → ℕ
  live : ℕ → X → Option Level
  kind : ℕ → X → Kind
  inner : ℕ → Level → Fin 3 → ℝ

variable {X : Type} [Fintype X] (p : Sheet) (t : Trace X)

def spent (i : ℕ) (x : X) := blockRate BUDGET_SIGN ^ t.fee i x

def quote (i : ℕ) (x : X) : ℝ :=
  spent t i x * (t.live i x).elim 1 p.value

def weight (i : ℕ) (j : Level) : ℝ :=
  𝔼 x, if t.live i x = some j then spent t i x else 0

def part (i : ℕ) (j : Level) (k : Kind) : ℝ :=
  𝔼 x, if t.live i x = some j ∧ t.kind i x = k then quote p t (i+1) x else 0

def OwnerCost : Prop :=
  ∀ i, i < 2^25 → ∀ j, t.inner i j 0 ≤ weight t i j * p.owner j

def Replay : Prop :=
  ∀ i, i < 2^25 → ∀ j, part p t i j .shared ≤ weight t i j * p.shared j

structure StageLaws : Prop where
  frozen : ∀ i, i < 2^25 → ∀ x, t.live i x = none → quote p t (i+1) x ≤ quote p t i x
  skip : ∀ i, i < 2^25 → ∀ j, part p t i j .skip ≤ weight t i j * p.skip j
  ht0 : ∀ i, i < 2^25 → ∀ j,
    t.inner i j 1 ≤ p.gain 0 * t.inner i j 0 + weight t i j * p.loss 0 j
  ht1 : ∀ i, i < 2^25 → ∀ j,
    t.inner i j 2 ≤ p.gain 1 * t.inner i j 1 + weight t i j * p.loss 1 j
  ht2 : ∀ i, i < 2^25 → ∀ j,
    part p t i j .fresh ≤ p.gain 2 * t.inner i j 2 + weight t i j * p.loss 2 j

theorem live_bound (laws : StageLaws p t) (replay : Replay p t) (owner : OwnerCost p t)
    {i : ℕ} (hi : i < 2^25) (j : Level) :
    part p t i j .skip + part p t i j .shared + part p t i j .fresh ≤
      weight t i j * p.value j := by
  have hw : 0 ≤ weight t i j := by
    apply Finset.expect_nonneg
    intro x _
    split
    · exact pow_nonneg (zero_le_one.trans (blockRate_one _)) _
    · exact le_rfl
  have h0 := mul_le_mul_of_nonneg_left (owner i hi j) (p.nonneg 0)
  have h1 := mul_le_mul_of_nonneg_left ((laws.ht0 i hi j).trans
    (add_le_add_left h0 _)) (p.nonneg 1)
  have h2 := mul_le_mul_of_nonneg_left ((laws.ht1 i hi j).trans
    (add_le_add_left h1 _)) (p.nonneg 2)
  refine (add_le_add (add_le_add (laws.skip i hi j) (replay i hi j))
    ((laws.ht2 i hi j).trans (add_le_add_left h2 _))).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (p.step j) hw)

end
end

section
open Alias29.Contest
open scoped BigOperators
noncomputable section

variable {X : Type} [Fintype X] (p : Sheet) (t : Trace X)

def restricted (i : ℕ) (j : Option Level) (f : X → ℝ) : ℝ :=
  𝔼 x, if t.live i x = j then f x else 0

theorem split_live (i : ℕ) (f : X → ℝ) :
    (𝔼 x, f x) = restricted t i none f + ∑ j : Level, restricted t i (some j) f := by
  unfold restricted
  rw [← Finset.expect_sum_comm, ← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro x _
  cases t.live i x <;> simp

theorem restricted_after (i : ℕ) (j : Level) :
    restricted t i (some j) (quote p t (i+1)) =
      part p t i j .skip + part p t i j .shared + part p t i j .fresh := by
  unfold restricted part
  rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro x _
  cases t.kind i x <;> simp

theorem restricted_before (i : ℕ) (j : Level) :
    restricted t i (some j) (quote p t i) = weight t i j * p.value j := by
  unfold restricted weight
  rw [Finset.expect_mul]
  apply Finset.expect_congr rfl
  intro x _
  by_cases e : t.live i x = some j <;> simp [e, quote]

theorem one_scan (laws : StageLaws p t) (replay : Replay p t) (owner : OwnerCost p t)
    {i : ℕ} (hi : i < 2^25) :
    (𝔼 x, quote p t (i+1) x) ≤ 𝔼 x, quote p t i x := by
  rw [split_live t i (quote p t (i+1)), split_live t i (quote p t i)]
  apply add_le_add
  · unfold restricted
    apply Finset.expect_le_expect
    intro x _
    split
    · exact laws.frozen i hi x ‹_›
    · exact le_rfl
  · apply Finset.sum_le_sum
    intro j _
    rw [restricted_after,restricted_before]
    exact live_bound p t laws replay owner hi j

theorem scans (laws : StageLaws p t) (replay : Replay p t) (owner : OwnerCost p t)
    (i : ℕ) (hi : i ≤ 2^25) :
    (𝔼 x, quote p t i x) ≤ 𝔼 x, quote p t 0 x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    exact (one_scan p t laws replay owner (i := i) hi).trans (ih (by omega))

end
end

section
open ShrincsGolf OracleComp Alias29.Contest
open Alias29.SignRetry.PaidLoop (room value2752)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open scoped BigOperators
noncomputable section

variable {A : Type} {s : Submission} {b : Keygen.Budget} {d : Keygen.Plan A}
    {sk : SecretKey} {D : Finset Query}

abbrev Sample (D : Finset Query) := Message × (D → BitVec 256)

def treeCost (d : Keygen.Plan A) (sk : SecretKey) (x : Sample D) :=
  compBlocks (extend D ∅ x.2) (d.tree sk)

def actual (signer : Submission) (sk : SecretKey) (x : Sample D) :=
  (evalWithAnswerFn (extend D ∅ x.2) (signer.run .sign (sk,x.1))).compressions

structure SetupTrace (signer : Submission) (sk : SecretKey) (d : Keygen.Plan A)
    (t : Trace (Sample D)) : Prop where
  setup : ∀ x, t.fee 0 x ≤ treeCost d sk x + 1
  initial : ∀ x, t.live 0 x = none ∨ t.live 0 x = some 0
  terminal : ∀ x, t.live (2^25) x = none
  dominates : ∀ x, actual signer sk x ≤ t.fee (2^25) x

theorem full_room :
    blockRate BUDGET_SIGN ^ 395260 * blockRate BUDGET_SIGN * 20324 ≤ (2 : ℝ)^16 := by
  have h := zero_le_one.trans (blockRate_one BUDGET_SIGN)
  refine (mul_le_mul_of_nonneg_left continuation_room
    (mul_nonneg (pow_nonneg h 395260) h)).trans ?_
  rw [value2752, ← pow_succ, ← pow_add]
  refine (pow_le_pow_right₀ (blockRate_one _) (show 395260+1+room ≤ BUDGET_SIGN by
    unfold room BUDGET_SIGN BUDGET_KEYGEN; decide)).trans ?_
  rw [blockRate, ← Real.rpow_mul_natCast (by norm_num), div_mul_cancel₀ _
    (by norm_num [BUDGET_SIGN])]
  norm_num

variable {signer : Submission} (p : Sheet) (t : Trace (Sample D))

theorem initial_quote (path : Keygen.Local s b d sk) (fit : b.bound < CYCLE_LIMIT)
    (cover : footprint (liftM (d.tree sk) : OracleComp World _) ⊆ D)
    (key : s.budgetMoment sk .keygen BUDGET_KEYGEN ≤ (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER)
    (setup : SetupTrace signer sk d t) :
    (𝔼 x, quote p t 0 x) ≤ (2 : ℝ)^16 := by
  let r := blockRate BUDGET_SIGN
  have hr : 0 ≤ r := zero_le_one.trans (blockRate_one _)
  have avg : (𝔼 x : Sample D, r ^ treeCost d sk x) ≤ r ^ 395260 := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    rw [← Fintype.expect_const (ι := Message) (r ^ 395260)]
    apply Finset.expect_le_expect
    intro m _
    exact tree_rate path fit cover key
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right avg hr) (show (0 : ℝ) ≤ 20324 by norm_num)).trans full_room)
  rw [Finset.expect_mul, Finset.expect_mul]
  apply Finset.expect_le_expect
  intro x _
  have small : (t.live 0 x).elim (1 : ℝ) p.value ≤ 20324 := by
    rcases setup.initial x with h|h
    · rw [h]; exact (by norm_num : (1 : ℝ) ≤ 20324)
    · rw [h]; exact p.start
  have fee : r ^ t.fee 0 x ≤ r ^ treeCost d sk x * r := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (blockRate_one _) (setup.setup x)
  exact (mul_le_mul_of_nonneg_left small (pow_nonneg hr (t.fee 0 x))).trans
    (mul_le_mul_of_nonneg_right fee (by norm_num))

def average (path : Keygen.Local s b d sk) (fit : b.bound < CYCLE_LIMIT)
    (cover : footprint (liftM (d.tree sk) : OracleComp World _) ⊆ D)
    (key : s.budgetMoment sk .keygen BUDGET_KEYGEN ≤ (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER)
    (covers : ∀ m, footprint (liftM (signer.run .sign (sk,m)) : OracleComp World _) ⊆ D)
    (setup : SetupTrace signer sk d t) (laws : StageLaws p t)
    (replay : Replay p t) (owner : OwnerCost p t) :
    AverageSign (fun m => signer.run .sign (sk,m)) where
  queries := D
  covers := covers
  count := actual signer sk
  dominates _ _ := le_rfl
  moment := by
    refine le_trans ?_ ((scans p t laws replay owner (2^25) le_rfl).trans
      (initial_quote p t path fit cover key setup))
    apply Finset.expect_le_expect
    intro x _
    rw [quote, setup.terminal]
    change _ ≤ spent t (2^25) x * 1
    rw [mul_one]
    exact pow_le_pow_right₀ (blockRate_one _) (setup.dominates x)

end
end

section
open ShrincsGolf OracleComp Alias29.Contest
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open Uniform2752.Asked (calls)
open Alias29.U2752.Top (root scanFull fullPass triples leaves root_blocks scanBlocks)
noncomputable section




def listBlocks (qs : List Query) : ℕ :=
  (qs.map Query.blocks).sum

@[simp] theorem listBlocks_nil : listBlocks [] = 0 := rfl

@[simp] theorem listBlocks_cons (q : Query) (qs : List Query) :
    listBlocks (q :: qs) = q.blocks + listBlocks qs := rfl

theorem listBlocks_append (xs ys : List Query) :
    listBlocks (xs ++ ys) = listBlocks xs + listBlocks ys := by
  simp only [listBlocks, List.map_append, List.sum_append]


theorem compBlocks_eq_listBlocks (h : Hash) {α : Type} (p : OracleComp HashSpec α) :
    compBlocks h p = listBlocks (calls h p) := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change q.blocks + compBlocks h (k (h q)) = q.blocks + listBlocks (calls h (k (h q)))
    rw [ih (h q)]



theorem root_blocks_eq_listBlocks (h : Hash) (sk : SecretKey) :
    compBlocks h (root scanFull sk) =
      380723 + listBlocks (calls h (fullPass (triples (evalWithAnswerFn h (leaves sk))))) := by
  rw [root_blocks, scanBlocks]
  exact congrArg (380723 + ·) (compBlocks_eq_listBlocks h _)




theorem setup_of_builder_scan (h : Hash) (sk : SecretKey)
    (builderBlocks exitBlocks : ℕ) (scanQs : List Query)
    (hbuilder : builderBlocks ≤ 380723)
    (hscan : scanQs = calls h (fullPass (triples (evalWithAnswerFn h (leaves sk)))))
    (hexit : exitBlocks ≤ 1) :
    builderBlocks + listBlocks scanQs + exitBlocks ≤ compBlocks h (root scanFull sk) + 1 := by
  rw [root_blocks_eq_listBlocks, hscan]
  omega





theorem terminal_of_guard {X : Type} (live : ℕ → X → Option Level)
    (h_guard : ∀ i x j, live i x = some j → i + 2^21 * j.val < 2^25) (x : X) :
    live (2^25) x = none := by
  cases h : live (2^25) x with
  | none => rfl
  | some j =>
    have hg := h_guard (2^25) x j h
    omega





def segmentFee {X : Type} (fee0 : X → ℕ) (stepFee : ℕ → X → ℕ)
    (live : ℕ → X → Option Level) : ℕ → X → ℕ
  | 0, x => fee0 x
  | i + 1, x =>
    match live i x with
    | none => segmentFee fee0 stepFee live i x
    | some _ => segmentFee fee0 stepFee live i x + stepFee i x


def segmentLive {X : Type} (live0 : X → Option Level)
    (nextLive : ℕ → X → Level → Option Level) : ℕ → X → Option Level
  | 0, x => live0 x
  | i + 1, x =>
    match segmentLive live0 nextLive i x with
    | none => none
    | some j => nextLive i x j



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

end
end

end Alias29.U2752.LogCap.Price
