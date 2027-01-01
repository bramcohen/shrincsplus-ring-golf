import SignLogCapMomentOwnerPrice2752
import SignLogCapMomentTraceData2752

/-! # Retargeting `CERT.3.2.6` (`hfresh_w`) onto `SignLogCapMomentTraceData2752`

Retargets `hfresh_w_of_stages` and `stageLaws_sheet15` directly onto `opus-d1`'s concrete
signing trace (`SignLogCapMomentTraceData2752`: `readyOf`, `liveAt`, `feeAt`, `fsAt`,
`scanQuery`, `scanReply`, `physKind`, `kindAt`, `readAt`, `transcript`, `msgTrace`, `onClass`):
* `widthAt`: width of scan `i` read from `physKind s sk tree mark i x`, with
  `kindAt_fresh_iff : kindAt ... = .fresh ∧ widthAt ... = w ↔ physKind ... = .fresh w`.
* `readBefore`, `transcriptBefore`, and `runAt_eq_of_transcriptBefore`: proved unconditionally
  via `Uniform2752.Asked.eval_on_calls` (agreement on the revealed table through step `n`
  fixes `runAt`, `runBlocks`, and `runState` at step `n`).
* `StageTimes` and concrete stage transcripts `τHT2`, `τHT1`, `τHT0` (each a finite type
  recording the stage boundary times and revealed `D → Option (BitVec 256)` tables) and
  concrete stage block costs `costHT2`, `costHT1`, `costHT0`, `costOwn`, `costTerm` defined
  as exact `runBlocks` differences.
* `hfresh_w_concrete`: proves `hfresh_w` on `msgTrace s sk tree mark m (sheetInner ...)`
  against `transcript s sk tree mark top i (m, ·)` and `widthAt`, discharging the fee telescoping
  inequality and all three constancy premises `hconst0`, `hconst1`, `hconst2` automatically
  from `runBlocks_mono` and `Uniform2752.Asked.eval_on_calls`.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
open Uniform2752.Digest (Mark History Place)
open Uniform2752.SignSheet15 (rate15 priceQ quotes15 nextValAt)
open Uniform2754.Calls (Width)
open Finset
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
open Classical

variable {D : Finset Query}
variable (s : Submission) (sk : SecretKey) (tree : Sample D → MachineState)
  (mark : Sample D → Mark)

/-! ## 1. Width on the concrete trace and `Asked.eval_on_calls` prefix constancy -/

/-- Width selected at scan `i` (`w16` on `.skip`). -/
def widthAt (i : ℕ) (x : Sample D) : Width :=
  match physKind s sk tree mark i x with
  | .fresh w => w
  | .shared _ w => w
  | .skip => .w16

theorem kindAt_fresh_iff (i : ℕ) (x : Sample D) (w : Width) :
    kindAt s sk tree mark i x = .fresh ∧ widthAt s sk tree mark i x = w ↔
      physKind s sk tree mark i x = .fresh w := by
  unfold kindAt widthAt
  cases h : physKind s sk tree mark i x <;> simp

/-- Queries issued in the first `n` steps of the sign run on `(m, g)`. -/
def readBefore (m : Message) (n : ℕ) (g : D → BitVec 256) : List Query :=
  Uniform2752.Asked.calls (hashOf (m, g))
    (Riscv.execute (s.image .sign) n (entryOf s sk (m, g)))

/-- Revealed table on `D` through step `n` of the sign run on `(m, g)`. -/
def transcriptBefore (m : Message) (n : ℕ) (g : D → BitVec 256) : D → Option (BitVec 256) :=
  fun q => if (q : Query) ∈ readBefore s sk m n g then some (g q) else none

/-- Agreement on `transcriptBefore` fixes the entire `n`-step evaluated run (`runAt`)
whenever all queries read in those `n` steps lie in `D`. -/
theorem runAt_eq_of_transcriptBefore (m : Message) (n : ℕ) (g₁ g₂ : D → BitVec 256)
    (hcov : ∀ q ∈ readBefore s sk m n g₁, q ∈ D)
    (heq : transcriptBefore s sk m n g₁ = transcriptBefore s sk m n g₂) :
    runAt s sk (m, g₁) n = runAt s sk (m, g₂) n := by
  unfold runAt
  symm
  apply Uniform2752.Asked.eval_on_calls
  intro q hq
  have hqD : q ∈ D := hcov q hq
  have hval := congrFun heq ⟨q, hqD⟩
  unfold transcriptBefore at hval
  simp only [hq, ↓reduceIte] at hval
  split_ifs at hval with hq2
  · have hg : g₁ ⟨q, hqD⟩ = g₂ ⟨q, hqD⟩ := Option.some.inj hval
    simp only [extend, dif_pos hqD, hg]
  · cases hval

theorem runBlocks_eq_of_transcriptBefore (m : Message) (n : ℕ) (g₁ g₂ : D → BitVec 256)
    (hcov : ∀ q ∈ readBefore s sk m n g₁, q ∈ D)
    (heq : transcriptBefore s sk m n g₁ = transcriptBefore s sk m n g₂) :
    runBlocks s sk (m, g₁) n = runBlocks s sk (m, g₂) n :=
  congrArg Riscv.Execution.compressions
    (runAt_eq_of_transcriptBefore s sk m n g₁ g₂ hcov heq)

/-! ## 2. Concrete stage boundary times, transcripts, and block costs -/

/-- Monotone stage boundary times within one fresh attempt at cut `i` and message `m`. -/
structure StageTimes (D : Finset Query) where
  tScan : (D → BitVec 256) → Fin (CYCLE_LIMIT + 1)
  tHT2  : (D → BitVec 256) → Fin (CYCLE_LIMIT + 1)
  tHT1  : (D → BitVec 256) → Fin (CYCLE_LIMIT + 1)
  tHT0  : (D → BitVec 256) → Fin (CYCLE_LIMIT + 1)
  tOwn  : (D → BitVec 256) → Fin (CYCLE_LIMIT + 1)
  mono1 : ∀ g, (tScan g).val ≤ (tHT2 g).val
  mono2 : ∀ g, (tHT2 g).val ≤ (tHT1 g).val
  mono3 : ∀ g, (tHT1 g).val ≤ (tHT0 g).val
  mono4 : ∀ g, (tHT0 g).val ≤ (tOwn g).val

abbrev Tr (D : Finset Query) := D → Option (BitVec 256)

/-- Post-HT2 concrete transcript fixing `tScan`, `tHT2`, and their revealed tables. -/
def τHT2 (m : Message) (st : StageTimes D) (g : D → BitVec 256) :
    Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) × Tr D × Tr D :=
  (st.tScan g, st.tHT2 g,
   transcriptBefore s sk m (st.tScan g).val g,
   transcriptBefore s sk m (st.tHT2 g).val g)

/-- Post-HT1 concrete transcript fixing `tScan..tHT1` and their revealed tables. -/
def τHT1 (m : Message) (st : StageTimes D) (g : D → BitVec 256) :
    Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) ×
      Tr D × Tr D × Tr D :=
  (st.tScan g, st.tHT2 g, st.tHT1 g,
   transcriptBefore s sk m (st.tScan g).val g,
   transcriptBefore s sk m (st.tHT2 g).val g,
   transcriptBefore s sk m (st.tHT1 g).val g)

/-- Post-HT0 concrete transcript fixing `tScan..tHT0` and their revealed tables. -/
def τHT0 (m : Message) (st : StageTimes D) (g : D → BitVec 256) :
    Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) ×
      Fin (CYCLE_LIMIT + 1) × Tr D × Tr D × Tr D × Tr D :=
  (st.tScan g, st.tHT2 g, st.tHT1 g, st.tHT0 g,
   transcriptBefore s sk m (st.tScan g).val g,
   transcriptBefore s sk m (st.tHT2 g).val g,
   transcriptBefore s sk m (st.tHT1 g).val g,
   transcriptBefore s sk m (st.tHT0 g).val g)

/-- Exact stage block costs as `runBlocks` differences along `st`. -/
def costHT2 (m : Message) (st : StageTimes D) (g : D → BitVec 256) : ℕ :=
  runBlocks s sk (m, g) (st.tHT2 g).val - runBlocks s sk (m, g) (st.tScan g).val

def costHT1 (m : Message) (st : StageTimes D) (g : D → BitVec 256) : ℕ :=
  runBlocks s sk (m, g) (st.tHT1 g).val - runBlocks s sk (m, g) (st.tHT2 g).val

def costHT0 (m : Message) (st : StageTimes D) (g : D → BitVec 256) : ℕ :=
  runBlocks s sk (m, g) (st.tHT0 g).val - runBlocks s sk (m, g) (st.tHT1 g).val

def costOwn (m : Message) (st : StageTimes D) (g : D → BitVec 256) : ℕ :=
  runBlocks s sk (m, g) (st.tOwn g).val - runBlocks s sk (m, g) (st.tHT0 g).val

def costTerm (m : Message) (i : ℕ) (st : StageTimes D) (g : D → BitVec 256) : ℕ :=
  feeAt s sk tree mark (i + 1) (m, g) - runBlocks s sk (m, g) (st.tOwn g).val

theorem costHT2_const (m : Message) (st : StageTimes D)
    (hcov : ∀ n g, n ≤ CYCLE_LIMIT → ∀ q ∈ readBefore s sk m n g, q ∈ D)
    {g₁ g₂ : D → BitVec 256} (h : τHT2 s sk m st g₁ = τHT2 s sk m st g₂) :
    costHT2 s sk m st g₁ = costHT2 s sk m st g₂ := by
  have hts : st.tScan g₁ = st.tScan g₂ := congrArg Prod.fst h
  have ht2 : st.tHT2 g₁ = st.tHT2 g₂ := congrArg (fun p => p.2.1) h
  have htrs : transcriptBefore s sk m (st.tScan g₁).val g₁ =
      transcriptBefore s sk m (st.tScan g₂).val g₂ := congrArg (fun p => p.2.2.1) h
  have htr2 : transcriptBefore s sk m (st.tHT2 g₁).val g₁ =
      transcriptBefore s sk m (st.tHT2 g₂).val g₂ := congrArg (fun p => p.2.2.2) h
  unfold costHT2
  rw [← hts] at htrs
  rw [← ht2] at htr2
  rw [← hts, ← ht2]
  rw [runBlocks_eq_of_transcriptBefore s sk m (st.tScan g₁).val g₁ g₂
        (hcov _ g₁ (Nat.le_of_lt_succ (st.tScan g₁).isLt)) htrs,
      runBlocks_eq_of_transcriptBefore s sk m (st.tHT2 g₁).val g₁ g₂
        (hcov _ g₁ (Nat.le_of_lt_succ (st.tHT2 g₁).isLt)) htr2]

theorem costHT2_HT1_const (m : Message) (st : StageTimes D)
    (hcov : ∀ n g, n ≤ CYCLE_LIMIT → ∀ q ∈ readBefore s sk m n g, q ∈ D)
    {g₁ g₂ : D → BitVec 256} (h : τHT1 s sk m st g₁ = τHT1 s sk m st g₂) :
    costHT2 s sk m st g₁ = costHT2 s sk m st g₂ ∧
    costHT1 s sk m st g₁ = costHT1 s sk m st g₂ := by
  have hts : st.tScan g₁ = st.tScan g₂ := congrArg Prod.fst h
  have ht2 : st.tHT2 g₁ = st.tHT2 g₂ := congrArg (fun p => p.2.1) h
  have ht1 : st.tHT1 g₁ = st.tHT1 g₂ := congrArg (fun p => p.2.2.1) h
  have htrs : transcriptBefore s sk m (st.tScan g₁).val g₁ =
      transcriptBefore s sk m (st.tScan g₂).val g₂ := congrArg (fun p => p.2.2.2.1) h
  have htr2 : transcriptBefore s sk m (st.tHT2 g₁).val g₁ =
      transcriptBefore s sk m (st.tHT2 g₂).val g₂ := congrArg (fun p => p.2.2.2.2.1) h
  have htr1 : transcriptBefore s sk m (st.tHT1 g₁).val g₁ =
      transcriptBefore s sk m (st.tHT1 g₂).val g₂ := congrArg (fun p => p.2.2.2.2.2) h
  unfold costHT2 costHT1
  rw [← hts] at htrs
  rw [← ht2] at htr2
  rw [← ht1] at htr1
  rw [← hts, ← ht2, ← ht1]
  rw [runBlocks_eq_of_transcriptBefore s sk m (st.tScan g₁).val g₁ g₂
        (hcov _ g₁ (Nat.le_of_lt_succ (st.tScan g₁).isLt)) htrs,
      runBlocks_eq_of_transcriptBefore s sk m (st.tHT2 g₁).val g₁ g₂
        (hcov _ g₁ (Nat.le_of_lt_succ (st.tHT2 g₁).isLt)) htr2,
      runBlocks_eq_of_transcriptBefore s sk m (st.tHT1 g₁).val g₁ g₂
        (hcov _ g₁ (Nat.le_of_lt_succ (st.tHT1 g₁).isLt)) htr1]
  exact ⟨rfl, rfl⟩

theorem costHT2_HT1_HT0_const (m : Message) (st : StageTimes D)
    (hcov : ∀ n g, n ≤ CYCLE_LIMIT → ∀ q ∈ readBefore s sk m n g, q ∈ D)
    {g₁ g₂ : D → BitVec 256} (h : τHT0 s sk m st g₁ = τHT0 s sk m st g₂) :
    costHT2 s sk m st g₁ = costHT2 s sk m st g₂ ∧
    costHT1 s sk m st g₁ = costHT1 s sk m st g₂ ∧
    costHT0 s sk m st g₁ = costHT0 s sk m st g₂ := by
  have hts : st.tScan g₁ = st.tScan g₂ := congrArg Prod.fst h
  have ht2 : st.tHT2 g₁ = st.tHT2 g₂ := congrArg (fun p => p.2.1) h
  have ht1 : st.tHT1 g₁ = st.tHT1 g₂ := congrArg (fun p => p.2.2.1) h
  have ht0 : st.tHT0 g₁ = st.tHT0 g₂ := congrArg (fun p => p.2.2.2.1) h
  have htrs : transcriptBefore s sk m (st.tScan g₁).val g₁ =
      transcriptBefore s sk m (st.tScan g₂).val g₂ := congrArg (fun p => p.2.2.2.2.1) h
  have htr2 : transcriptBefore s sk m (st.tHT2 g₁).val g₁ =
      transcriptBefore s sk m (st.tHT2 g₂).val g₂ := congrArg (fun p => p.2.2.2.2.2.1) h
  have htr1 : transcriptBefore s sk m (st.tHT1 g₁).val g₁ =
      transcriptBefore s sk m (st.tHT1 g₂).val g₂ := congrArg (fun p => p.2.2.2.2.2.2.1) h
  have htr0 : transcriptBefore s sk m (st.tHT0 g₁).val g₁ =
      transcriptBefore s sk m (st.tHT0 g₂).val g₂ := congrArg (fun p => p.2.2.2.2.2.2.2) h
  unfold costHT2 costHT1 costHT0
  rw [← hts] at htrs
  rw [← ht2] at htr2
  rw [← ht1] at htr1
  rw [← ht0] at htr0
  rw [← hts, ← ht2, ← ht1, ← ht0]
  rw [runBlocks_eq_of_transcriptBefore s sk m (st.tScan g₁).val g₁ g₂
        (hcov _ g₁ (Nat.le_of_lt_succ (st.tScan g₁).isLt)) htrs,
      runBlocks_eq_of_transcriptBefore s sk m (st.tHT2 g₁).val g₁ g₂
        (hcov _ g₁ (Nat.le_of_lt_succ (st.tHT2 g₁).isLt)) htr2,
      runBlocks_eq_of_transcriptBefore s sk m (st.tHT1 g₁).val g₁ g₂
        (hcov _ g₁ (Nat.le_of_lt_succ (st.tHT1 g₁).isLt)) htr1,
      runBlocks_eq_of_transcriptBefore s sk m (st.tHT0 g₁).val g₁ g₂
        (hcov _ g₁ (Nat.le_of_lt_succ (st.tHT0 g₁).isLt)) htr0]
  exact ⟨rfl, rfl, rfl⟩

theorem feeAt_le_stage_sum (m : Message) (i : ℕ) (st : StageTimes D) (g : D → BitVec 256)
    (b₀ : ℕ)
    (hscan : runBlocks s sk (m, g) (st.tScan g).val ≤ b₀ + 1) :
    feeAt s sk tree mark (i + 1) (m, g) ≤
      b₀ + 1 + costHT2 s sk m st g + costHT1 s sk m st g +
        costHT0 s sk m st g + costOwn s sk m st g +
        costTerm s sk tree mark m i st g := by
  have hm1 := runBlocks_mono s sk (m, g) (st.mono1 g)
  have hm2 := runBlocks_mono s sk (m, g) (st.mono2 g)
  have hm3 := runBlocks_mono s sk (m, g) (st.mono3 g)
  have hm4 := runBlocks_mono s sk (m, g) (st.mono4 g)
  unfold costHT2 costHT1 costHT0 costOwn costTerm
  omega

/-! ## 3. Concrete `hfresh_w` retargeted onto `SignLogCapMomentTraceData2752` (`CERT.3.2.6`) -/

/-- Retargets `hfresh_w_of_stages` onto `opus-d1`'s concrete `SignLogCapMomentTraceData2752`
definitions (`msgTrace`, `transcript`, `widthAt`, `feeAt`, `liveAt`, `kindAt`, `fsAt`),
automatically discharging fee telescoping and all three prefix-constancy conditions
(`hconst0`, `hconst1`, `hconst2`) from `runBlocks_mono` and `Uniform2752.Asked.eval_on_calls`. -/
theorem hfresh_w_concrete {α : Type} (top : OracleComp HashSpec α) (m : Message) {i : ℕ} {j : Level}
    (c : Tr D) (q₀ : D) (b₀ : ℕ) (mk : Mark) (fs : History Place) (w : Width)
    (st : StageTimes D)
    (succ3 succ2 succ1 succ0 : (D → BitVec 256) → Prop)
    (hcov : ∀ n g, n ≤ CYCLE_LIMIT → ∀ q ∈ readBefore s sk m n g, q ∈ D)
    (hclass : ∀ g, transcript s sk tree mark top i (m, g) = c →
      liveAt s sk tree mark i (m, g) = some j →
      kindAt s sk tree mark i (m, g) = .fresh →
      widthAt s sk tree mark i (m, g) = w →
      scanQuery s sk i (m, g) = q₀.val ∧
      mark (m, g) = mk ∧
      fsAt s sk tree mark i (m, g) = fs ∧
      runBlocks s sk (m, g) (st.tScan g).val ≤ b₀ + 1)
    (hstop : ∀ g, transcript s sk tree mark top i (m, g) = c →
      liveAt s sk tree mark i (m, g) = some j →
      kindAt s sk tree mark i (m, g) = .fresh →
      widthAt s sk tree mark i (m, g) = w →
      (¬ succ3 g → costHT1 s sk m st g = 0 ∧ costHT0 s sk m st g = 0 ∧
        costOwn s sk m st g = 0 ∧ costTerm s sk tree mark m i st g = 0 ∧
        (liveAt s sk tree mark (i + 1) (m, g)).elim 1 sheet15Flow.value ≤
          (nextValAt quotes15 j : ℝ)) ∧
      (succ3 g → ¬ succ2 g → costHT0 s sk m st g = 0 ∧ costOwn s sk m st g = 0 ∧
        costTerm s sk tree mark m i st g = 0 ∧
        (liveAt s sk tree mark (i + 1) (m, g)).elim 1 sheet15Flow.value ≤
          (nextValAt quotes15 j : ℝ)) ∧
      (succ3 g → succ2 g → ¬ succ1 g → costOwn s sk m st g = 0 ∧
        costTerm s sk tree mark m i st g = 0 ∧
        (liveAt s sk tree mark (i + 1) (m, g)).elim 1 sheet15Flow.value ≤
          (nextValAt quotes15 j : ℝ)) ∧
      (succ3 g → succ2 g → succ1 g → ¬ succ0 g →
        costTerm s sk tree mark m i st g = 0 ∧
        (liveAt s sk tree mark (i + 1) (m, g)).elim 1 sheet15Flow.value ≤
          (nextValAt quotes15 j : ℝ)) ∧
      (succ3 g → succ2 g → succ1 g → succ0 g →
        costTerm s sk tree mark m i st g ≤ 154 ∧
        liveAt s sk tree mark (i + 1) (m, g) = none))
    (hstage0 : ∀ d₀,
      let R := blockRate BUDGET_SIGN
      let E₀ := fun g => transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g ∧ succ1 g
      (𝔼 g : D → BitVec 256, if τHT0 s sk m st g = d₀ then
        (if E₀ g then
          R ^ costOwn s sk m st g *
            (if succ0 g then (priceQ 154 : ℝ) else (nextValAt quotes15 j : ℝ))
         else 0) else 0) ≤
      (y0AtWidthQ j w : ℝ) *
        (𝔼 g : D → BitVec 256, if τHT0 s sk m st g = d₀ then
          (if E₀ g then (1 : ℝ) else 0) else 0))
    (hstage1 : ∀ d₁,
      let R := blockRate BUDGET_SIGN
      let E₁ := fun g => transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g
      (𝔼 g : D → BitVec 256, if τHT1 s sk m st g = d₁ then
        (if E₁ g then
          R ^ costHT0 s sk m st g *
            (if succ1 g then (y0AtWidthQ j w : ℝ) else (nextValAt quotes15 j : ℝ))
         else 0) else 0) ≤
      (y1AtWidthQ j w : ℝ) *
        (𝔼 g : D → BitVec 256, if τHT1 s sk m st g = d₁ then
          (if E₁ g then (1 : ℝ) else 0) else 0))
    (hstage2 : ∀ d₂,
      let R := blockRate BUDGET_SIGN
      let E₂ := fun g => transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w ∧ succ3 g
      (𝔼 g : D → BitVec 256, if τHT2 s sk m st g = d₂ then
        (if E₂ g then
          R ^ costHT1 s sk m st g *
            (if succ2 g then (y1AtWidthQ j w : ℝ) else (nextValAt quotes15 j : ℝ))
         else 0) else 0) ≤
      (y2AtWidthQ j w : ℝ) *
        (𝔼 g : D → BitVec 256, if τHT2 s sk m st g = d₂ then
          (if E₂ g then (1 : ℝ) else 0) else 0))
    (hstage3 :
      let R := blockRate BUDGET_SIGN
      let E₃ := fun g => transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w
      (𝔼 g : D → BitVec 256, if E₃ g then
        R ^ costHT2 s sk m st g *
          (if succ3 g then (y2AtWidthQ j w : ℝ) else (nextValAt quotes15 j : ℝ))
       else 0) ≤
      (y3AtWidthQ j w : ℝ) *
        (𝔼 g : D → BitVec 256, if transcript s sk tree mark top i (m, g) = c ∧
          Uniform2752.PhysSelect.kind mk fs (g q₀) = .fresh w then (1 : ℝ) else 0)) :
    let t := msgTrace s sk tree mark m
      (sheetInner sheet15Flow (fun k g => feeAt s sk tree mark k (m, g))
        (fun k g => liveAt s sk tree mark k (m, g)))
    (𝔼 g : D → BitVec 256, if transcript s sk tree mark top i (m, g) = c then
      (if liveAt s sk tree mark i (m, g) = some j ∧
          kindAt s sk tree mark i (m, g) = .fresh ∧
          widthAt s sk tree mark i (m, g) = w
       then quote sheet15Flow t (i + 1) g else 0) else 0) ≤
    (blockRate BUDGET_SIGN ^ b₀ * (rate15 : ℝ) * (freshSlope j * zWidth w + freshOffset j)) *
      (𝔼 g : D → BitVec 256,
        if transcript s sk tree mark top i (m, g) = c ∧
          Uniform2752.PhysSelect.kind mk fs (g q₀) = .fresh w
        then (1 : ℝ) else 0) := by
  let t := msgTrace s sk tree mark m
    (sheetInner sheet15Flow (fun k g => feeAt s sk tree mark k (m, g))
      (fun k g => liveAt s sk tree mark k (m, g)))
  refine hfresh_w_of_stages t (fun g => transcript s sk tree mark top i (m, g)) c q₀ b₀ mk fs
    (fun g => widthAt s sk tree mark i (m, g)) w
    (τHT2 s sk m st) (τHT1 s sk m st) (τHT0 s sk m st)
    succ3 succ2 succ1 succ0
    (costHT2 s sk m st) (costHT1 s sk m st) (costHT0 s sk m st) (costOwn s sk m st)
    (costTerm s sk tree mark m i st) ?_ hstage0 hstage1 hstage2 hstage3
    (fun _ _ _ h1 h2 => costHT2_HT1_HT0_const s sk m st hcov (h1.trans h2.symm))
    (fun _ _ _ h1 h2 => costHT2_HT1_const s sk m st hcov (h1.trans h2.symm))
    (fun _ _ _ h1 h2 => costHT2_const s sk m st hcov (h1.trans h2.symm))
  intro g hc hl hk hw
  obtain ⟨hq, hmk, hfs, hscan⟩ := hclass g hc hl hk hw
  obtain ⟨hf3, hf2, hf1, hf0, hs0⟩ := hstop g hc hl hk hw
  have hpk : physKind s sk tree mark i (m, g) = .fresh w :=
    (kindAt_fresh_iff s sk tree mark i (m, g) w).mp ⟨hk, hw⟩
  have hsel : Uniform2752.PhysSelect.kind mk fs (g q₀) = .fresh w := by
    have hrep : scanReply s sk i (m, g) = g q₀ := by
      unfold scanReply hashOf
      rw [hq, extend, dif_pos q₀.property]
    rw [← hmk, ← hfs, ← hrep]
    exact hpk
  exact ⟨hsel, feeAt_le_stage_sum s sk tree mark m i st g b₀ hscan, hf3, hf2, hf1, hf0, hs0⟩

#print axioms kindAt_fresh_iff
#print axioms runAt_eq_of_transcriptBefore
#print axioms runBlocks_eq_of_transcriptBefore
#print axioms costHT2_const
#print axioms costHT2_HT1_const
#print axioms costHT2_HT1_HT0_const
#print axioms feeAt_le_stage_sum
#print axioms hfresh_w_concrete

end
end Alias29.U2752.LogCap.Price
