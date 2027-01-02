import SignLogCapMomentObs2752
import SignLogCapMomentHashCongr2752
import SignLogCapMomentNextCut2752
import SignLogCapMomentChain2752
import EvaluatedExecuteSplit

/-! # The concrete fresh tail (CERT.3.2.7, `htail_fiber`)

See docs/reduction/SignLogCapMomentChain2752.md, section "The concrete chain".

* `runAt_stable`, `runOpen_down`: a stopped run stays stopped, with the same result.
* `feeAt_succ_cut`, `cutAt_of_live`: at a live cut `i`, the fee of `i+1` is `Cuts.cut (i+1)` and
  cut `i` is at `cutTime i`.
* `status_of_ready`: a cut at a `Ready` state is live.
* `ctxOf`, `repHash`: the stage context (keygen view, the seed reply, the scan reply, the entry
  event) and a hash that carries the two replies; `seed_agree`, `index_agree`.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Uniform2752.Digest (Place Mark)
open Finset BigOperators
noncomputable section
set_option autoImplicit false
open Classical

variable {D : Finset Query} (sk : SecretKey)

/-! ### Run facts -/

theorem runAt_stable {x : Sample D} {t : ℕ} (hx : (runAt sub sk x t).exit ≠ .unfinished) {n : ℕ}
    (hn : t ≤ n) : runAt sub sk x n = runAt sub sk x t := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold runAt
  rw [evaluated_execute_split]
  exact resume_of_ne _ _ hx

theorem runOpen_down {x : Sample D} {a b : ℕ} (hab : a ≤ b) (hb : runOpen sub sk x b) :
    runOpen sub sk x a := by
  by_contra ha
  have e := runAt_stable sk (x := x) ha hab
  exact ha (by unfold runOpen at hb ⊢; rw [← e]; exact hb)

theorem runBlocks_stable {x : Sample D} {t : ℕ} (hx : ¬ runOpen sub sk x t) {n : ℕ} (hn : t ≤ n) :
    runBlocks sub sk x n = runBlocks sub sk x t := by
  unfold runBlocks
  rw [runAt_stable sk hx hn]

variable (tree : Sample D → MachineState) (mark : Sample D → Mark)

theorem feeAt_succ_cut {i : ℕ} {x : Sample D} {j : Level}
    (hl : liveAt sub sk tree mark i x = some j) :
    feeAt sub sk tree mark (i + 1) x =
      Cuts.cut (readyOf sub sk tree mark x) (runOpen sub sk x) (runState sub sk x) CYCLE_LIMIT
        (runBlocks sub sk x) (i + 1) := by
  have e := Cuts.segment_fee (L := CYCLE_LIMIT) (readyOf sub sk tree mark) (runOpen sub sk)
    (runState sub sk) (runBlocks sub sk) (runBlocks_mono sub sk) x (i + 1)
  have hl' : segmentLive
      (fun y => Cuts.status (readyOf sub sk tree mark y) (runOpen sub sk y) (runState sub sk y)
        CYCLE_LIMIT 0)
      (fun i y _ => Cuts.status (readyOf sub sk tree mark y) (runOpen sub sk y)
        (runState sub sk y) CYCLE_LIMIT (i + 1)) i x = some j := hl
  have hs : segmentLive
      (fun y => Cuts.status (readyOf sub sk tree mark y) (runOpen sub sk y) (runState sub sk y)
        CYCLE_LIMIT 0)
      (fun i y _ => Cuts.status (readyOf sub sk tree mark y) (runOpen sub sk y)
        (runState sub sk y) CYCLE_LIMIT (i + 1)) (i + 1) x =
      Cuts.status (readyOf sub sk tree mark x) (runOpen sub sk x) (runState sub sk x) CYCLE_LIMIT
        (i + 1) := by
    unfold segmentLive
    rw [hl']
  rw [hs] at e
  by_cases h1 : Cuts.status (readyOf sub sk tree mark x) (runOpen sub sk x) (runState sub sk x)
      CYCLE_LIMIT (i + 1) = none
  · rw [if_pos h1] at e
    unfold Cuts.cut
    rw [if_pos h1]
    exact e
  · rw [if_neg h1] at e
    exact e

theorem cutAt_of_live {i : ℕ} {x : Sample D} {j : Level}
    (hl : liveAt sub sk tree mark i x = some j) :
    Cuts.cutAt (readyOf sub sk tree mark x) (runOpen sub sk x) (runState sub sk x) CYCLE_LIMIT i =
      some (cutTime sub sk (readyOf sub sk tree mark) i x, j.val) := by
  have st := Cuts.segment_status (L := CYCLE_LIMIT) (readyOf sub sk tree mark) (runOpen sub sk)
    (runState sub sk) x i j hl
  obtain ⟨n, e, ht, _⟩ := Cuts.status_some st
  rw [e]
  unfold cutTime
  rw [ht]

/-- A cut at a `Ready` state is live. -/
theorem status_of_ready {i n k : ℕ} {x : Sample D}
    (e : Cuts.cutAt (readyOf sub sk tree mark x) (runOpen sub sk x) (runState sub sk x) CYCLE_LIMIT
      i = some (n, k)) :
    Cuts.status (readyOf sub sk tree mark x) (runOpen sub sk x) (runState sub sk x) CYCLE_LIMIT i
      ≠ none := by
  have hr := (Cuts.cutAt_spec e).2.2
  have ha := LogCap.Ready.active hr
  unfold Cuts.status
  rw [e]
  simp only
  rw [dif_pos]
  · exact Option.some_ne_none _
  · exact ha

/-! ### The stage context -/

variable {α : Type} (top : OracleComp HashSpec α) (m : Message) (i : ℕ)
  (r0 : (D → BitVec 256) → Prop)

/-- The start state of the sign run at message `m`. -/
def zM : MachineState := initialState sub .sign (sk, m)

/-- The stage context: keygen view, seed reply, scan reply, entry event. -/
abbrev Ctx (D : Finset Query) := (D → Option (BitVec 256)) × BitVec 256 × BitVec 256 × Prop

def ctxOf (g : D → BitVec 256) : Ctx D :=
  (keyView top ((m, g) : Sample D), hashOf ((m, g) : Sample D) (SaltWire.seed (zM sk m)),
    hashOf ((m, g) : Sample D) (SaltWire.index (zM sk m) (hashOf ((m, g) : Sample D)) i), r0 g)

/-- A hash carrying the seed reply and the scan reply of a context. -/
def repHash (c : Ctx D) : Hash := fun q =>
  if q = SaltWire.seed (zM sk m) then c.2.1
  else if q = SaltWire.stream (zM sk m) c.2.1 (BitVec.ofNat 64 i) then c.2.2.1 else 0

theorem repHash_seed (c : Ctx D) :
    @Eq (BitVec 256) (repHash sk m i c (SaltWire.seed (zM sk m))) c.2.1 := by
  unfold repHash
  rw [if_pos rfl]

theorem index_rep (c : Ctx D) :
    SaltWire.index (zM sk m) (repHash sk m i c) i =
      SaltWire.stream (zM sk m) c.2.1 (BitVec.ofNat 64 i) := by
  unfold SaltWire.index
  rw [repHash_seed]

theorem seed_agree (g : D → BitVec 256) :
    @Eq (BitVec 256) (hashOf ((m, g) : Sample D) (SaltWire.seed (zM sk m)))
      (repHash sk m i (ctxOf sk top m i r0 g) (SaltWire.seed (zM sk m))) :=
  (repHash_seed sk m i (ctxOf sk top m i r0 g)).symm

/-- The scan reply agrees, over an abstract hash `h` whose seed and scan replies the context
holds. -/
theorem index_agree_of {h : Hash} (c : Ctx D)
    (hs : @Eq (BitVec 256) c.2.1 (h (SaltWire.seed (zM sk m))))
    (hi : @Eq (BitVec 256) c.2.2.1 (h (SaltWire.index (zM sk m) h i))) :
    @Eq (BitVec 256) (h (SaltWire.index (zM sk m) h i))
      (repHash sk m i c (SaltWire.index (zM sk m) (repHash sk m i c) i)) := by
  have hq' : SaltWire.index (zM sk m) h i = SaltWire.stream (zM sk m) c.2.1 (BitVec.ofNat 64 i) := by
    unfold SaltWire.index
    rw [hs]
  rw [index_rep]
  rw [hq'] at hi ⊢
  generalize hq : SaltWire.stream (zM sk m) c.2.1 (BitVec.ofNat 64 i) = q at hi ⊢
  unfold repHash
  by_cases h1 : q = SaltWire.seed (zM sk m)
  · rw [if_pos h1, hs, h1]
  · rw [if_neg h1, if_pos hq.symm]
    exact hi.symm

theorem index_agree (g : D → BitVec 256) :
    @Eq (BitVec 256)
      (hashOf ((m, g) : Sample D) (SaltWire.index (zM sk m) (hashOf ((m, g) : Sample D)) i))
      (repHash sk m i (ctxOf sk top m i r0 g)
        (SaltWire.index (zM sk m) (repHash sk m i (ctxOf sk top m i r0 g)) i)) :=
  index_agree_of sk m i (ctxOf sk top m i r0 g) rfl rfl

/-! ### The concrete stages -/

variable (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
  (mark0 : Message → (D → Option (BitVec 256)) → Mark) (j : Level) (st : Fin 3)

/-- The run with its (time-constant) context. -/
def runC (g : D → BitVec 256) (n : ℕ) : Riscv.Execution × Ctx D :=
  (runAt sub sk ((m, g) : Sample D) n, ctxOf sk top m i r0 g)

/-- The observation at time `T`: the revealed table and the context. -/
def obsC (T : ℕ) (g : D → BitVec 256) : (D → Option (BitVec 256)) × Ctx D :=
  (obsAt sub sk m T g, ctxOf sk top m i r0 g)

/-- The cut states for cut `i+1` at counts `j` and `j+1`, read with the context. -/
def readyC (c : Ctx D) (v : MachineState) : Prop :=
  LogCap.Cut (LogCap.Ready (zM sk m) (tree0 m c.1) (repHash sk m i c) (mark0 m c.1)) (i + 1) j.val v ∨
    LogCap.Cut (LogCap.Ready (zM sk m) (tree0 m c.1) (repHash sk m i c) (mark0 m c.1))
      (i + 1) (j.val + 1) v

/-- Unfinished before the fuel. -/
def openC (t : ℕ) (e : Riscv.Execution × Ctx D) : Prop :=
  t < CYCLE_LIMIT ∧ e.1.exit = .unfinished

/-- Stage `n` stops at a pass state (`Next n`), a cut state for cut `i+1`, a stop or the fuel. -/
def StopC (Next : ℕ → Ctx D → MachineState → Prop) (n t : ℕ) (e : Riscv.Execution × Ctx D) : Prop :=
  ¬ openC t e ∨ Next n e.2 e.1.state ∨ readyC sk m i tree0 mark0 j e.2 e.1.state

def PassC (Next : ℕ → Ctx D → MachineState → Prop) (n t : ℕ) (e : Riscv.Execution × Ctx D) : Prop :=
  openC t e ∧ Next n e.2 e.1.state ∧ ¬ readyC sk m i tree0 mark0 j e.2 e.1.state

def FailC (_n t : ℕ) (e : Riscv.Execution × Ctx D) : Prop :=
  ¬ openC t e ∨ readyC sk m i tree0 mark0 j e.2 e.1.state

/-- Stage `0` starts at the prefix end. -/
def e0C (g : D → BitVec 256) : ℕ :=
  prefTime sk (keyedView tree0 top) (keyedView mark0 top) st i ((m, g) : Sample D)

theorem hdetC : ∀ T g g', obsC sk top m i r0 T g = obsC sk top m i r0 T g' →
    ∀ n, n ≤ T → runC sk top m i r0 g n = runC sk top m i r0 g' n := by
  intro T g g' e n hn
  unfold obsC at e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  unfold runC
  rw [runAt_det sub sk m e1 hn, e2]

theorem hmonoC : ∀ T T' g g', T ≤ T' → obsC sk top m i r0 T' g = obsC sk top m i r0 T' g' →
    obsC sk top m i r0 T g = obsC sk top m i r0 T g' := by
  intro T T' g g' hT e
  unfold obsC at e ⊢
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  rw [obsAt_mono sub sk m hT e1, e2]

/-- The cut states with the context are the cut states of the sample. -/
theorem readyC_iff (g : D → BitVec 256) (v : MachineState) :
    readyC sk m i tree0 mark0 j (ctxOf sk top m i r0 g) v ↔
      LogCap.Cut (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top) ((m, g) : Sample D))
          (i + 1) j.val v ∨
        LogCap.Cut (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top) ((m, g) : Sample D))
          (i + 1) (j.val + 1) v := by
  have e := (seed_agree sk top m i r0 g).symm
  unfold readyC readyOf
  exact or_congr (cut_congr e) (cut_congr e)

/-- A scan state for cut `i` is no ready state for cut `i+1`. -/
theorem not_ready_succ {z tr : MachineState} {h h' : Hash} {mk : Mark} {i' a b : ℕ}
    {v : MachineState} (r : LogCap.Ready z tr h mk i' a v) : ¬ LogCap.Ready z tr h' mk (i' + 1) b v := by
  rintro ⟨fs', d'⟩
  obtain ⟨fs, d⟩ := r
  have e := d.ix.symm.trans d'.ix
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- Between cut `i` and the prefix end there is no cut state for cut `i+1`. -/
theorem prefix_quiet {g : D → BitVec 256}
    (hl : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j)
    {t : ℕ} (h1 : cutTime sub sk (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top)) i ((m, g) : Sample D) ≤ t) (h2 : t < e0C sk top m i tree0 mark0 st g)
    (hU : runOpen sub sk ((m, g) : Sample D) t) :
    ¬ (LogCap.Cut (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top) ((m, g) : Sample D)) (i + 1) j.val (runState sub sk ((m, g) : Sample D) t) ∨
      LogCap.Cut (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top) ((m, g) : Sample D)) (i + 1) (j.val + 1) (runState sub sk ((m, g) : Sample D) t)) := by
  intro hc
  unfold e0C prefTime at h2
  rw [hl] at h2
  dsimp only at h2
  split at h2
  · rename_i hex
    refine Nat.find_min hex h2 ⟨h1, Or.inl ⟨hU, ?_⟩⟩
    exact Or.inr hc
  · exact absurd h1 (Nat.not_le_of_lt h2)

theorem le_e0C {g : D → BitVec 256}
    (hl : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j) :
    cutTime sub sk (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top)) i ((m, g) : Sample D) ≤ e0C sk top m i tree0 mark0 st g := by
  unfold e0C prefTime
  rw [hl]
  dsimp only
  split
  · rename_i hex
    exact (Nat.find_spec hex).1
  · exact le_rfl

variable (Next : ℕ → Ctx D → MachineState → Prop)

/-- Before the end of a reached stage there is no ready state for cut `i+1`. -/
theorem quietC {g : D → BitVec 256}
    (hl : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j)
    (n : ℕ) (hp : (∀ k, k < n → PassC sk m i tree0 mark0 j Next k (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (k + 1) g)
        (runC sk top m i r0 g (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (k + 1) g)))) {t : ℕ}
    (h1 : cutTime sub sk (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top)) i ((m, g) : Sample D) < t) (h2 : t < Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (n + 1) g) (hL : t < CYCLE_LIMIT)
    (hU : runOpen sub sk ((m, g) : Sample D) t) :
    ¬ (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top) ((m, g) : Sample D) (i + 1) j.val (runState sub sk ((m, g) : Sample D) t) ∨
      readyOf sub sk (keyedView tree0 top) (keyedView mark0 top) ((m, g) : Sample D) (i + 1) (j.val + 1) (runState sub sk ((m, g) : Sample D) t)) := by
  intro hr
  have hc : LogCap.Cut (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top) ((m, g) : Sample D)) (i + 1) j.val (runState sub sk ((m, g) : Sample D) t) ∨
      LogCap.Cut (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top) ((m, g) : Sample D)) (i + 1) (j.val + 1) (runState sub sk ((m, g) : Sample D) t) :=
    hr.imp Or.inl Or.inl
  by_cases hm : t < e0C sk top m i tree0 mark0 st g
  · exact prefix_quiet sk top m i tree0 mark0 j st hl h1.le hm hU hc
  · refine Chain.stage_quiet (run := runC sk top m i r0) (e0C sk top m i tree0 mark0 st)
      (StopC sk m i tree0 mark0 j Next) (PassC sk m i tree0 mark0 j Next)
      (fun t e => openC t e ∧ readyC sk m i tree0 mark0 j e.2 e.1.state)
      (fun _ _ _ hb => Or.inr (Or.inr hb.2)) (fun _ _ _ hp hb => hp.2.2 hb.2) g n hp t
      (Nat.le_of_not_lt hm) h2 ⟨⟨hL, hU⟩, ?_⟩
    exact (readyC_iff sk top m i r0 tree0 mark0 j g _).mpr hc

/-- **The concrete fresh tail.** For any stage pass predicates `Next`, the stage-0 bound of
`tail_chain` on the actual sign run at message `m`, with the fee of cut `i+1` and the prefix end
of stratum `st`. Inputs taken as given: `hlive` (the entry event is at a live cut `i` at level
`j`), `hclosing` (no blocks after a limit state), `hfailV` (the value after a failure), and the
stage laws `hS`, `hF` and the owner end `hend`. -/
theorem tail_concrete (N : ℕ) (V : (D → BitVec 256) → ℝ) (R v Yout : ℝ) (A f : ℕ → ℝ)
    (hR1 : 1 ≤ R) (hv : 0 ≤ v) (hY : 0 ≤ Yout) (hA : ∀ n, 0 ≤ A n) (hf : ∀ n, 0 ≤ f n)
    (hV0 : ∀ g, 0 ≤ V g)
    (hlive : ∀ g, r0 g →
      liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j)
    (hclosing : ∀ g t, r0 g → t < CYCLE_LIMIT → runOpen sub sk ((m, g) : Sample D) t →
      (runState sub sk ((m, g) : Sample D) t).pc = 0x136c →
      (¬ LogCap.Active (i + 1) j.val ∨ ¬ LogCap.Active (i + 1) (j.val + 1)) →
      ∀ n', t ≤ n' → runBlocks sub sk ((m, g) : Sample D) n' = runBlocks sub sk ((m, g) : Sample D) t)
    (hfailV : ∀ n, n < N → ∀ g, r0 g → (∀ k, k < n → PassC sk m i tree0 mark0 j Next k (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (k + 1) g)
        (runC sk top m i r0 g (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (k + 1) g))) →
      FailC sk m i tree0 mark0 j n (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (n + 1) g) (runC sk top m i r0 g (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (n + 1) g)) → V g ≤ v)
    (hS : ∀ n, n < N → ∀ c,
      (𝔼 g : D → BitVec 256, if Chain.stageObs (runC sk top m i r0) (obsC sk top m i r0)
          (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) n g = c ∧
          (r0 g ∧ (∀ k, k < n → PassC sk m i tree0 mark0 j Next k (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (k + 1) g)
        (runC sk top m i r0 g (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (k + 1) g)))) ∧
          PassC sk m i tree0 mark0 j Next n (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (n + 1) g) (runC sk top m i r0 g (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (n + 1) g))
        then R ^ ((runC sk top m i r0 g (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (n + 1) g)).1.compressions -
          (runC sk top m i r0 g (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) n g)).1.compressions) else 0) ≤
        A n * 𝔼 g : D → BitVec 256, if Chain.stageObs (runC sk top m i r0) (obsC sk top m i r0)
          (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) n g = c ∧
          (r0 g ∧ (∀ k, k < n → PassC sk m i tree0 mark0 j Next k (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (k + 1) g)
        (runC sk top m i r0 g (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (k + 1) g)))) then (1 : ℝ) else 0)
    (hF : ∀ n, n < N → ∀ c,
      (𝔼 g : D → BitVec 256, if Chain.stageObs (runC sk top m i r0) (obsC sk top m i r0)
          (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) n g = c ∧
          (r0 g ∧ (∀ k, k < n → PassC sk m i tree0 mark0 j Next k (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (k + 1) g)
        (runC sk top m i r0 g (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (k + 1) g)))) ∧
          FailC sk m i tree0 mark0 j n (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (n + 1) g) (runC sk top m i r0 g (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (n + 1) g))
        then R ^ ((runC sk top m i r0 g (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (n + 1) g)).1.compressions -
          (runC sk top m i r0 g (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) n g)).1.compressions) else 0) ≤
        f n * 𝔼 g : D → BitVec 256, if Chain.stageObs (runC sk top m i r0) (obsC sk top m i r0)
          (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) n g = c ∧
          (r0 g ∧ (∀ k, k < n → PassC sk m i tree0 mark0 j Next k (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (k + 1) g)
        (runC sk top m i r0 g (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (k + 1) g)))) then (1 : ℝ) else 0)
    (hend : ∀ g, r0 g →
      (∀ k, k < N → PassC sk m i tree0 mark0 j Next k (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (k + 1) g)
        (runC sk top m i r0 g (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (k + 1) g))) →
      R ^ (feeAt sub sk (keyedView tree0 top) (keyedView mark0 top) (i + 1) ((m, g) : Sample D) -
        (runC sk top m i r0 g (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) N g)).1.compressions) * V g ≤ Yout) :
    ∀ c, (𝔼 g : D → BitVec 256, if Chain.stageObs (runC sk top m i r0) (obsC sk top m i r0)
          (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) 0 g = c ∧ r0 g then
          R ^ (feeAt sub sk (keyedView tree0 top) (keyedView mark0 top) (i + 1) ((m, g) : Sample D) -
            (runC sk top m i r0 g (e0C sk top m i tree0 mark0 st g)).1.compressions) * V g else 0) ≤
        Chain.back N A f v Yout 0 * 𝔼 g : D → BitVec 256, if Chain.stageObs (runC sk top m i r0)
          (obsC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) 0 g = c ∧
          r0 g then (1 : ℝ) else 0 := by
  intro c
  have key := Chain.tail_chain (run := runC sk top m i r0) (obs := obsC sk top m i r0) N
    (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (PassC sk m i tree0 mark0 j Next)
    (FailC sk m i tree0 mark0 j) r0 (fun e => e.1.compressions)
    (fun g => feeAt sub sk (keyedView tree0 top) (keyedView mark0 top) (i + 1) ((m, g) : Sample D))
    V R v Yout A f hR1 hv hY hA hf hV0 (hdetC sk top m i r0) (hmonoC sk top m i r0)
    (by
    intro x y e
    have e2 := congrArg Prod.snd e
    simp only [Chain.stageObs] at e2
    unfold obsC at e2
    obtain ⟨_, e3⟩ := Prod.mk.inj e2
    have e4 := congrArg (fun c : Ctx D => c.2.2.2) e3
    exact Iff.of_eq e4
    )
    (by
    intro g a b hab
    exact runBlocks_mono sub sk _ hab
    )
    (by
    intro n _ g _ _
    have ex : ∃ t, Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) n g ≤ t ∧ StopC sk m i tree0 mark0 j Next n t (runC sk top m i r0 g t) :=
      ⟨max CYCLE_LIMIT (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) n g), le_max_right _ _,
        Or.inl fun ho => absurd ho.1 (Nat.not_lt_of_le (le_max_left _ _))⟩
    have hs := Chain.firstAfter_spec (runC sk top m i r0) ex
    rw [← Chain.stageEnd_succ] at hs
    rcases hs with ho | hn' | hr'
    · exact Or.inr (Or.inl ho)
    · by_cases ho : openC (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (n + 1) g) (runC sk top m i r0 g (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (n + 1) g))
      · by_cases hrr : readyC sk m i tree0 mark0 j (runC sk top m i r0 g (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (n + 1) g)).2
            (runC sk top m i r0 g (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (n + 1) g)).1.state
        · exact Or.inr (Or.inr hrr)
        · exact Or.inl ⟨ho, hn', hrr⟩
      · exact Or.inr (Or.inl ho)
    · exact Or.inr (Or.inr hr')
    )
    (by
    intro n _ g hr hp hpt
    obtain ⟨⟨htL, hU⟩, _, hnr⟩ := hpt
    have hl := hlive g hr
    change runBlocks sub sk ((m, g) : Sample D) (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (n + 1) g) ≤ _
    rw [feeAt_succ_cut sk _ _ hl]
    refine Cuts.fee_ge (runBlocks_mono sub sk _) (cutAt_of_live sk _ _ hl) ?_ htL.le
    intro t h1 h2 hL hU'
    rcases Nat.lt_or_eq_of_le h2 with h2 | rfl
    · exact quietC sk top m i r0 tree0 mark0 j st Next hl n hp h1 h2 hL hU'
    · intro hrd
      exact hnr ((readyC_iff sk top m i r0 tree0 mark0 j g _).mpr (hrd.imp Or.inl Or.inl))
    )
    (by
    intro n hn g hr hp hfl
    refine ⟨?_, hfailV n hn g hr hp hfl⟩
    have hl := hlive g hr
    change _ ≤ runBlocks sub sk ((m, g) : Sample D) (Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (n + 1) g)
    rw [feeAt_succ_cut sk _ _ hl]
    have hcut := cutAt_of_live sk _ _ hl
    have mono := runBlocks_mono sub sk ((m, g) : Sample D)
    set t := Chain.stageEnd (runC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) (n + 1) g with ht
    by_cases ho : openC t (runC sk top m i r0 g t)
    · obtain ⟨htL, hU⟩ := ho
      have hrd : readyC sk m i tree0 mark0 j (ctxOf sk top m i r0 g)
          (runState sub sk ((m, g) : Sample D) t) := by
        rcases hfl with ho' | hrd
        · exact absurd ⟨htL, hU⟩ ho'
        · exact hrd
      have hrd' := (readyC_iff sk top m i r0 tree0 mark0 j g _).mp hrd
      have q : ∀ t', cutTime sub sk (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top)) i ((m, g) : Sample D) < t' → t' < t → t' < CYCLE_LIMIT →
          runOpen sub sk ((m, g) : Sample D) t' →
          ¬ (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top) ((m, g) : Sample D) (i + 1) j.val (runState sub sk ((m, g) : Sample D) t') ∨
            readyOf sub sk (keyedView tree0 top) (keyedView mark0 top) ((m, g) : Sample D) (i + 1) (j.val + 1) (runState sub sk ((m, g) : Sample D) t')) :=
        fun t' a b c d => quietC sk top m i r0 tree0 mark0 j st Next hl n hp a b c d
      by_cases hR : readyOf sub sk (keyedView tree0 top) (keyedView mark0 top) ((m, g) : Sample D) (i + 1) j.val (runState sub sk ((m, g) : Sample D) t) ∨
          readyOf sub sk (keyedView tree0 top) (keyedView mark0 top) ((m, g) : Sample D) (i + 1) (j.val + 1) (runState sub sk ((m, g) : Sample D) t)
      · have h0 : cutTime sub sk (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top)) i ((m, g) : Sample D) ≤ t := le_trans (le_e0C sk top m i tree0 mark0 j st hl)
          (Chain.stageEnd_mono (runC sk top m i r0) (e0C sk top m i tree0 mark0 st)
            (StopC sk m i tree0 mark0 j Next) g (Nat.zero_le (n + 1)))
        have hnt : cutTime sub sk (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top)) i ((m, g) : Sample D) < t := by
          rcases Nat.lt_or_eq_of_le h0 with h | h
          · exact h
          · exfalso
            have hri := (Cuts.cutAt_spec hcut).2.2
            rw [← h] at hR
            rcases hR with r | r
            · exact not_ready_succ hri r
            · exact not_ready_succ hri r
        obtain ⟨k, e⟩ := Cuts.next_at hcut hnt htL hU hR q
        rw [Cuts.fee_at hcut hnt htL hU hR q (status_of_ready sk _ _ e)]
      · have hlim : (runState sub sk ((m, g) : Sample D) t).pc = 0x136c ∧
            (¬ LogCap.Active (i + 1) j.val ∨ ¬ LogCap.Active (i + 1) (j.val + 1)) := by
          rcases hrd' with (r | ⟨na, pc⟩) | (r | ⟨na, pc⟩)
          · exact absurd (Or.inl r) hR
          · exact ⟨pc, Or.inl na⟩
          · exact absurd (Or.inr r) hR
          · exact ⟨pc, Or.inr na⟩
        have hcl := hclosing g t hr htL hU hlim.1 hlim.2
        unfold Cuts.cut
        split
        · exact (hcl _ htL.le).le
        · rename_i hs
          obtain ⟨j', hj⟩ := Option.ne_none_iff_exists'.mp hs
          obtain ⟨m'', e, ht', _⟩ := Cuts.status_some hj
          rw [ht']
          have quietT : Cuts.Quiet (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top) ((m, g) : Sample D)) (runOpen sub sk ((m, g) : Sample D))
              (runState sub sk ((m, g) : Sample D)) CYCLE_LIMIT i j.val (cutTime sub sk (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top)) i ((m, g) : Sample D)) t := by
            intro t' a b c d
            rcases Nat.lt_or_eq_of_le b with b | rfl
            · exact q t' a b c d
            · exact hR
          exact (hcl m'' (Cuts.next_after hcut quietT e).le).le
    · by_cases hL : CYCLE_LIMIT ≤ t
      · exact Cuts.fee_le_late mono hL
      · have hU : ¬ runOpen sub sk ((m, g) : Sample D) t := fun hU => ho ⟨Nat.lt_of_not_le hL, hU⟩
        refine Cuts.fee_le_exit mono (fun a b hab hb => runOpen_down sk hab hb)
          (fun n' hn' => runBlocks_stable sk hU hn') hcut ?_ hU (Nat.le_of_not_le hL)
        intro t' a b c d
        rcases Nat.lt_or_eq_of_le b with b | rfl
        · exact quietC sk top m i r0 tree0 mark0 j st Next hl n hp a b c d
        · exact absurd d hU
    )
    (fun n hn c => by convert hS n hn c)
    (fun n hn c => by convert hF n hn c)
    hend
  convert key c

/-- **`hend` from an output cost.** If the output after the last pass costs at most `K`
blocks to cut `i+1` and the value there is at most `w`, the owner output is at most `R ^ K * w`
(price note: `K = 154`, `w = 1`, `Y_{-1} = price(154)`). -/
theorem out_bound {R : ℝ} (hR1 : 1 ≤ R) {fee b K : ℕ} (hc : fee - b ≤ K) {V w : ℝ} (hV0 : 0 ≤ V)
    (hV : V ≤ w) : R ^ (fee - b) * V ≤ R ^ K * w :=
  mul_le_mul (pow_le_pow_right₀ hR1 hc) hV hV0 (pow_nonneg (zero_le_one.trans hR1) _)

/-- Prefix's `tailCost` is the exponent of the chain. -/
theorem tailCost_eq (g : D → BitVec 256) :
    tailCost sk (keyedView tree0 top) (keyedView mark0 top) st i ((m, g) : Sample D) =
      feeAt sub sk (keyedView tree0 top) (keyedView mark0 top) (i + 1) ((m, g) : Sample D) -
        (runC sk top m i r0 g (e0C sk top m i tree0 mark0 st g)).1.compressions := rfl

/-- **`htail_fiber` form.** From the stage-0 bound of `tail_concrete` (`hchain`): on every class
set `d` of the stage-0 class, the tail integrand on the entry event `r0` is at most `Y` times the
mass of any wider event `Ev`, for any `Y ≥ back 0`. The integrand is
`R ^ tailCost * V` with Prefix's `tailCost` of stratum `st`. -/
theorem htail_concrete (N : ℕ) (V : (D → BitVec 256) → ℝ) (R v Yout Y : ℝ) (A f : ℕ → ℝ)
    (hv : 0 ≤ v) (hY : 0 ≤ Yout) (hA : ∀ n, 0 ≤ A n) (hf : ∀ n, 0 ≤ f n)
    (Ev : (D → BitVec 256) → Prop) (hEv : ∀ g, r0 g → Ev g) (hYb : Chain.back N A f v Yout 0 ≤ Y)
    (hchain : ∀ c, (𝔼 g : D → BitVec 256, if Chain.stageObs (runC sk top m i r0) (obsC sk top m i r0)
          (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) 0 g = c ∧ r0 g then
          R ^ (feeAt sub sk (keyedView tree0 top) (keyedView mark0 top) (i + 1) ((m, g) : Sample D) -
            (runC sk top m i r0 g (e0C sk top m i tree0 mark0 st g)).1.compressions) * V g else 0) ≤
        Chain.back N A f v Yout 0 * 𝔼 g : D → BitVec 256, if Chain.stageObs (runC sk top m i r0)
          (obsC sk top m i r0) (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) 0 g = c ∧
          r0 g then (1 : ℝ) else 0)
    (d : Set (D → BitVec 256)) :
    (𝔼 g : D → BitVec 256, if {y | Chain.stageObs (runC sk top m i r0) (obsC sk top m i r0)
          (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) 0 y =
        Chain.stageObs (runC sk top m i r0) (obsC sk top m i r0)
          (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) 0 g} = d then
        (if r0 g then R ^ tailCost sk (keyedView tree0 top) (keyedView mark0 top) st i ((m, g) : Sample D) * V g
          else 0) else 0) ≤
      Y * 𝔼 g : D → BitVec 256, if {y | Chain.stageObs (runC sk top m i r0) (obsC sk top m i r0)
          (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) 0 y =
        Chain.stageObs (runC sk top m i r0) (obsC sk top m i r0)
          (e0C sk top m i tree0 mark0 st) (StopC sk m i tree0 mark0 j Next) 0 g} = d then
        (if Ev g then (1 : ℝ) else 0) else 0 := by
  have key := Chain.tail_fiber_sets
    (Chain.stageObs (runC sk top m i r0) (obsC sk top m i r0) (e0C sk top m i tree0 mark0 st)
      (StopC sk m i tree0 mark0 j Next) 0) r0 Ev
    (fun g => R ^ tailCost sk (keyedView tree0 top) (keyedView mark0 top) st i ((m, g) : Sample D) * V g)
    (Chain.back N A f v Yout 0) Y (fun c => by
      convert hchain c using 5
      exact tailCost_eq sk top m i r0 tree0 mark0 st _)
    (Chain.back_nonneg hA hf hv hY 0) hYb hEv d
  exact key

#print axioms runAt_stable
#print axioms runOpen_down
#print axioms runBlocks_stable
#print axioms feeAt_succ_cut
#print axioms cutAt_of_live
#print axioms status_of_ready
#print axioms seed_agree
#print axioms index_agree_of
#print axioms index_agree
#print axioms hdetC
#print axioms hmonoC
#print axioms readyC_iff
#print axioms not_ready_succ
#print axioms prefix_quiet
#print axioms quietC
#print axioms tail_concrete
#print axioms htail_concrete
#print axioms out_bound

end
end Alias29.U2752.LogCap.Price
