import SignLogCapStop2752
import CapRowBounds2752
import SignRowsReplay2752
import Uniform2752SelectorReads

/-!
Prefix-weighted moving-limit rates, replay/row consumer, and `CapSigning` constructor for the
15-payment bounded failure-log signer (`docs/reduction/Uniform2754WorkerThreeLogTermination2752.md`
§5–§6 and `docs/reduction/Uniform2754WorkerThreeLogCap2752.md` §3–§4).

This module contains no concrete image imports and is generic in `sub : Submission`,
`mark : Digest.Mark`, `visit`, `S`, `lost`, `C`, and `R`. It connects:
1. Upward scan counter `i` and payment counter `j` (active while `Active i j`, equivalently
   `j < 15 ∧ i < 2 ^ 25 - j * 2 ^ 21`) to `Uniform2752.Loop.step` at `remFuel i = 2 ^ 25 - 1 - i`
   (`capDriver`, `loopCap`, `gaveUpCap_iff_stopped`, `cap_local_loop`).
2. Selective repaint on `RetryPrefix.Env Dom (2 ^ 25)` (`ReadyCap`, `capAccess`, `cap_resample`,
   `cap_moves`, `skip_frame_cap`, `CapFrameRate`, `cap_rates`) producing
   `CapAccess.Moves` and `CapAccess.Rates ... u v` for `SignLogCapStop2752`.
3. Per-row capped stage consumer (`CapRowInput`, `CapRowInput.bound : CapFrameRate ...`)
   combining `Phys.ReplayFacts` (`shared_fails_low`), `Phys.RegionsApart` (`tail_unlocked`),
   and `CapRowBounds.CappedFirstPass` (`CapInside.bound`, `CapFour.le`, `cap_frame_le_rat`).
4. Top-level `CapSigning` assembly (`capSigning`, `cap_joint_weighted`, `cap_joint_lt`,
   `cap_joint_lt_of_gaveUpCap`, `cap_failures`) against `CostBound.joint`.
-/

namespace Uniform2752.GiveUp.Phys.LogCapPrefix

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec OracleComp.EvalDist
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.Shortage (Ans)
open Short2755.Primary.RootGame.Alias29.External.Experiment (Placement)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf nonce_index Loaded)
open Uniform2752.SignRows (idx Stages)
open Uniform2752.CapRowBounds (CappedFirstPass CapInside CapFour capShare sumCapShare
  skip_rate_le_u cap_frame_le_rat)
open Alias29.U2752 Alias29.U2752.SignLogCapPotential Alias29.U2752.SignLogCapStop
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators ENNReal

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
attribute [local irreducible] footprint seed message index stream msg

local instance : NeZero SignLogCapPotential.N :=
  ⟨by unfold SignLogCapPotential.N SignLogCapPotential.D; decide⟩

/-! ### 1. Generic `CapAccess.resample` and decision-indicator bridges -/

theorem isSkip_eq_skipped {S : Type} (d : Decision S) :
    isSkip d = (skipped d : ℝ) := by
  cases d <;> simp [isSkip, skipped]

theorem isRetry_eq_retried {S : Type} (d : Decision S) :
    isRetry d = (retried d : ℝ) := by
  cases d <;> simp [isRetry, retried]

/-- Moving-limit counterpart of `RetryPrefix.Access.resample`: local skip and retry bounds on a
mean-preserving refresh that stays within `a.free` imply prefix-weighted `a.Rates step u' v'`. -/
theorem cap_resample {S X Ω : Type} [Fintype X] [Fintype Ω] [Nonempty Ω]
    {a : CapAccess S X} {step : ℕ → ℕ → S → X → Decision S} {u' v' : ℚ}
    (refresh : ℕ → ℕ → S → X → Ω → X)
    (mean : ∀ i j, Active i j → ∀ h (G : X → ℝ),
      (𝔼 x, 𝔼 o, G (refresh i j h x o)) = 𝔼 x, G x)
    (free : ∀ i j, Active i j → ∀ h x, a.ready i j h x →
      ∀ o, a.free i j h x (refresh i j h x o))
    (law : ∀ i j, Active i j → ∀ h x, a.ready i j h x →
      (𝔼 o, (skipped (step i j h (refresh i j h x o)) : ℝ)) ≤ (u' : ℝ) ∧
      (𝔼 o, (retried (step i j h (refresh i j h x o)) : ℝ)) ≤ (v' : ℝ)) :
    a.Rates step u' v' := by
  intro i j h W hact ok
  have keep (x : X) (nz : W x ≠ 0) (o : Ω) :=
    (ok.2 x nz).2 _ (free i j hact h x (ok.2 x nz).1 o)
  have use (x : X) (nz : W x ≠ 0) := law i j hact h x (ok.2 x nz).1
  constructor
  · refine RetryPrefix.Access.weighted _ (mean i j hact h) ok.1 keep
      (fun x => by cases step i j h x <;> simp [isSkip])
      (fun x nz => ?_)
    simpa only [isSkip_eq_skipped] using (use x nz).1
  · refine RetryPrefix.Access.weighted _ (mean i j hact h) ok.1 keep
      (fun x => by cases step i j h x <;> simp [isRetry])
      (fun x nz => ?_)
    simpa only [isRetry_eq_retried] using (use x nz).2

/-! ### 2. Upward-counter `capDriver`, moving-limit `loopCap`, and `CapLocalStep` -/

/-- Moving scan limit `bound j = 2 ^ 25 - j * 2 ^ 21` (`Cap.bound` in `SignLogCapLive2752`). -/
def bound (j : ℕ) : ℕ := 2 ^ 25 - j * 2 ^ 21

theorem active_j_lt {i j : ℕ} (h : Active i j) : j < 15 := h.1

theorem active_i_lt {i j : ℕ} (h : Active i j) : i < 2 ^ 25 := by
  unfold Active K N at h
  unfold D at h
  omega

/-- `Active i j` is equivalent to the machine's moving scan limit `x26 = bound j = 2 ^ 25 - j * 2 ^ 21`
together with the `15`-payment cap `j < 15`. -/
theorem active_iff_limit (i j : ℕ) :
    Active i j ↔ j < 15 ∧ i < bound j := by
  unfold Active K N bound
  unfold D
  omega

/-- Adapter from `Cap.Live` downward counters `(n, k)` (`0 < n ≤ 2 ^ 25`, `0 < k`, `k ≤ 15`,
`2 ^ 25 - n < bound (15 - k)`) to upward `Active (2 ^ 25 - n) (15 - k)`. -/
theorem active_of_live_counters {n k : ℕ} (_hn : 0 < n ∧ n ≤ 2 ^ 25) (hk : 0 < k)
    (hk15 : k ≤ 15) (hopen : 2 ^ 25 - n < bound (15 - k)) :
    Active (2 ^ 25 - n) (15 - k) :=
  (active_iff_limit (2 ^ 25 - n) (15 - k)).mpr ⟨by omega, hopen⟩

/-- Remaining full-window fuel index `2 ^ 25 - 1 - i` corresponding to upward scan counter `i`. -/
def remFuel (i : ℕ) : ℕ := 2 ^ 25 - 1 - i

theorem remFuel_lt {i : ℕ} (hi : i < 2 ^ 25) : remFuel i < 2 ^ 25 := by
  unfold remFuel
  omega

theorem remFuel_add_one {i : ℕ} (hi : i < 2 ^ 25) : remFuel i + 1 = 2 ^ 25 - i := by
  unfold remFuel
  omega

theorem sub_remFuel {i : ℕ} (hi : i < 2 ^ 25) : 2 ^ 25 - 1 - remFuel i = i := by
  unfold remFuel
  omega

theorem nonce_remFuel (base : Salt) {i : ℕ} (hi : i < 2 ^ 25) :
    nonce base (2 ^ 25) (remFuel i) = base + ((i : ℕ) : Salt) := by
  unfold nonce
  rw [sub_remFuel hi]

/-- Upward-counter fixed-hash driver for `SignLogCapStop` calling `Loop.step` at `remFuel i`. -/
def capDriver {Pl Out : Type} (J : Job Pl Out) (m : Message) (s : MachineState) :
    ℕ → ℕ → History Pl → Hash → Decision (History Pl) :=
  fun i _ fs h =>
    Uniform2752.Loop.step J m (start (h (seed s))) (2 ^ 25) h (remFuel i) fs

theorem capAttempt_eq_attempt {Pl Out : Type} (J : Job Pl Out) (m : Message)
    (s : MachineState) (Dom : Finset Query) (i j k : ℕ) (fs : History Pl)
    (x : RetryPrefix.Env Dom (2 ^ 25)) :
    capAttempt (capDriver J m s) s Dom i j fs x =
      RetryPrefix.attempt J m s Dom (2 ^ 25) (remFuel i) k fs x := rfl

/-- Online hash-oracle loop with moving scan limit `bound j = 2 ^ 25 - j * 2 ^ 21` and `15` slots. -/
def loopCapAux {Pl Out : Type} (J : Job Pl Out) (m : Message) (base : Salt) :
    ℕ → ℕ → ℕ → History Pl → OracleComp HashSpec (Option Out)
  | 0, _, _, _ => pure none
  | fuel + 1, i, j, fs =>
    if j < 15 ∧ i < bound j then do
      let y ← hQuery (msg (base + ((i : ℕ) : Salt)) m)
      match J.select fs y with
      | none => loopCapAux J m base fuel (i + 1) j fs
      | some p =>
        let o ← J.visit (base + ((i : ℕ) : Salt)) y p
        match o with
        | .inl stage => loopCapAux J m base fuel (i + 1) (j + 1) ((p, stage) :: fs)
        | .inr b => pure (some b)
    else pure none

/-- Online moving-limit loop starting from `(i, j, fs)` with remaining scan fuel `2 ^ 25 - i`. -/
def loopCap {Pl Out : Type} (J : Job Pl Out) (m : Message) (base : Salt)
    (i j : ℕ) (fs : History Pl) : OracleComp HashSpec (Option Out) :=
  loopCapAux J m base (2 ^ 25 - i) i j fs

/-- Boolean give-up predicate of the seeded moving-limit loop under `h`. -/
def gaveUpCap {Pl Out : Type} (J : Job Pl Out) (m : Message) (s : MachineState) (h : Hash) :
    Bool :=
  (evalWithAnswerFn h (loopCap J m (start (h (seed s))) 0 0 [])).isNone

private theorem eval_hQuery_eq (h : Hash) (q : Query) :
    evalWithAnswerFn h (hQuery q) = h q := rfl

theorem loopCap_isNone_iff_runCap {Pl Out : Type} (J : Job Pl Out) (m : Message)
    (s : MachineState) (h : Hash) :
    ∀ (fuel i j : ℕ) (fs : History Pl),
      ((evalWithAnswerFn h (loopCapAux J m (start (h (seed s))) fuel i j fs)).isNone = true ↔
        runCap (capDriver J m s) fuel i j fs h = true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i j fs
    rw [loopCapAux, runCap]
    split_ifs <;> simp [evalWithAnswerFn_pure]
  | succ fuel ih =>
    intro i j fs
    by_cases hact : Active i j
    · have hlim : j < 15 ∧ i < bound j := (active_iff_limit i j).mp hact
      have hi : i < 2 ^ 25 := active_i_lt hact
      have hnonce := nonce_remFuel (start (h (seed s))) hi
      rw [loopCapAux, if_pos hlim, runCap, if_pos hact]
      dsimp only [capDriver, Uniform2752.Loop.step]
      rw [hnonce, evalWithAnswerFn_bind, eval_hQuery_eq]
      cases hs : J.select fs (h (msg (start (h (seed s)) + ((i : ℕ) : Salt)) m)) with
      | none =>
        dsimp only []
        exact ih (i + 1) j fs
      | some p =>
        dsimp only []
        rw [evalWithAnswerFn_bind]
        cases hv : evalWithAnswerFn h
            (J.visit (start (h (seed s)) + ((i : ℕ) : Salt))
              (h (msg (start (h (seed s)) + ((i : ℕ) : Salt)) m)) p) with
        | inl stage =>
          dsimp only []
          exact ih (i + 1) (j + 1) ((p, stage) :: fs)
        | inr b =>
          simp [evalWithAnswerFn_pure]
    · have hnlim : ¬ (j < 15 ∧ i < bound j) :=
        fun h => hact ((active_iff_limit i j).mpr h)
      rw [loopCapAux, if_neg hnlim, runCap, if_neg hact]
      simp [evalWithAnswerFn_pure]

/-- Equivalence between `gaveUpCap J m s h = true` and `stopped (capDriver J m s) 0 0 [] h = 1`. -/
theorem gaveUpCap_iff_stopped {Pl Out : Type} (J : Job Pl Out) (m : Message)
    (s : MachineState) (h : Hash) :
    gaveUpCap J m s h = true ↔ stopped (capDriver J m s) 0 0 [] h = 1 := by
  unfold gaveUpCap loopCap stopped
  rw [SignLogCapPotential.N_eq]
  have hiff := loopCap_isNone_iff_runCap J m s h (2 ^ 25 - 0) 0 0 []
  cases hr : runCap (capDriver J m s) (2 ^ 25 - 0) 0 0 [] h
  · rw [hr] at hiff
    have hno : ¬ (evalWithAnswerFn h
        (loopCapAux J m (start (h (seed s))) (2 ^ 25 - 0) 0 0 [])).isNone = true :=
      fun hyes => Bool.noConfusion (hiff.mp hyes)
    exact ⟨fun hyes => (hno hyes).elim, fun h1 => by norm_num at h1⟩
  · have hyes : (evalWithAnswerFn h
        (loopCapAux J m (start (h (seed s))) (2 ^ 25 - 0) 0 0 [])).isNone = true :=
      hiff.mpr hr
    exact ⟨fun _ => by norm_num, fun _ => hyes⟩

/-- Moving-limit salt locality `CapLocalStep` derived directly from `Loop.VisitReads` and `Loaded`. -/
theorem cap_local_loop {Pl Out : Type} (J : Job Pl Out) (m : Message) (s : MachineState)
    (loaded : Loaded s m) (h : Hash) (reads : Uniform2752.Loop.VisitReads J s (2 ^ 25) h) :
    CapLocalStep s (capDriver J m s) h := by
  have hloc := Uniform2752.Loop.local_loop J m s (slots := 26)
    (by decide : 2 ^ 25 ≤ 2 ^ 64) (Uniform2752.Loop.message_eq loaded) h reads
  intro i j fs hact g hout hprior
  have hi : i < 2 ^ 25 := active_i_lt hact
  have hn : remFuel i < 2 ^ 25 := remFuel_lt hi
  exact hloc (remFuel i) hn 0 (by decide) fs g
    ⟨hout, fun r hr => hprior r (by unfold remFuel at hr; omega)⟩

/-! ### 3. `ReadyCap`, `capAccess`, and `cap_moves` -/

section PrefixMoves

variable {Out : Type} {Dom : Finset Query}

/-- Moving-limit readiness on `RetryPrefix.Env Dom (2 ^ 25)` at upward counters `(i, j)`. -/
def ReadyCap (s : MachineState) (mark : Digest.Mark)
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
    (good : RetryPrefix.Env Dom (2 ^ 25) → Prop)
    (i j : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env Dom (2 ^ 25)) : Prop :=
  (fs.length = j ∧ i ≤ 2 ^ 25) ∧ EstablishedPhys s mark visit (2 ^ 25 - i) fs x ∧ good x

theorem readyCap_start (s : MachineState) (mark : Digest.Mark)
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
    (good : RetryPrefix.Env Dom (2 ^ 25) → Prop)
    (x : RetryPrefix.Env Dom (2 ^ 25)) (hx : good x) :
    ReadyCap s mark visit good 0 0 [] x :=
  ⟨⟨by simp, by decide⟩, trivial, hx⟩

theorem readyCap_length {s : MachineState} {mark : Digest.Mark}
    {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
    {good : RetryPrefix.Env Dom (2 ^ 25) → Prop}
    {i j : ℕ} {fs : History Digest.Place} {x : RetryPrefix.Env Dom (2 ^ 25)}
    (hact : Active i j) (hr : ReadyCap s mark visit good i j fs x) :
    fs.length < 15 := by
  rw [hr.1.1]
  exact active_j_lt hact

theorem readyCap_to_readyPhys {s : MachineState} {mark : Digest.Mark}
    {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
    {good : RetryPrefix.Env Dom (2 ^ 25) → Prop}
    {i j : ℕ} {fs : History Digest.Place} {x : RetryPrefix.Env Dom (2 ^ 25)}
    (hact : Active i j) (hr : ReadyCap s mark visit good i j fs x) :
    ReadyPhys s mark visit good (remFuel i + 1) ((25 - j) + 1) fs x := by
  have hi : i < 2 ^ 25 := active_i_lt hact
  have hj : j < 15 := active_j_lt hact
  rw [remFuel_add_one hi]
  refine ⟨⟨?_, by omega⟩, hr.2.1, hr.2.2⟩
  have hlen := hr.1.1
  omega

private theorem establishedPhys_cons (s : MachineState) (mark : Digest.Mark)
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
    {r : ℕ} {f : Digest.Place × Stage} {older : History Digest.Place}
    {x : RetryPrefix.Env Dom (2 ^ 25)} :
    EstablishedPhys s mark visit r (f :: older) x ↔
      (∃ n' : ℕ, r ≤ n' ∧ n' < 2 ^ 25 ∧
        selectPhys mark older (x.2 (Refresh.pos (2 ^ 25) n')) = some f.1 ∧
        evalWithAnswerFn (RetryPrefix.table s x)
          ((jobPhys mark visit).visit (nonce (baseOf s (extend Dom ∅ x.1)) (2 ^ 25) n')
            (x.2 (Refresh.pos (2 ^ 25) n')) f.1) = Sum.inl f.2) ∧
      EstablishedPhys s mark visit r older x := Iff.rfl

private theorem establishedPhys_mono (s : MachineState) (mark : Digest.Mark)
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
    {r r' : ℕ} (hr : r' ≤ r) :
    ∀ (fs : History Digest.Place) (x : RetryPrefix.Env Dom (2 ^ 25)),
      EstablishedPhys s mark visit r fs x → EstablishedPhys s mark visit r' fs x
  | [], _, _ => trivial
  | f :: older, x, h => by
    obtain ⟨⟨n', h1, h2, h3, h4⟩, rest⟩ := (establishedPhys_cons s mark visit).1 h
    exact (establishedPhys_cons s mark visit).2
      ⟨⟨n', le_trans hr h1, h2, h3, h4⟩, establishedPhys_mono s mark visit hr older x rest⟩

/-- Characterize an active `CapNext` transition of `capAttempt (capDriver (jobPhys mark visit) m s)`. -/
theorem capNext_phys {s : MachineState} {m : Message} {mark : Digest.Mark}
    {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
    (loaded : Loaded s m) {i j i' j' : ℕ} (hact : Active i j)
    (x : RetryPrefix.Env Dom (2 ^ 25)) (fs g : History Digest.Place)
    (next : CapNext i j (capAttempt (capDriver (jobPhys mark visit) m s) s Dom i j fs x) i' j' g) :
    let n := remFuel i
    (i' = i + 1 ∧ j' = j ∧ g = fs ∧
      selectPhys mark fs (x.2 (Refresh.pos (2 ^ 25) n)) = none ∧
      RetryPrefix.Next (25 - j)
        (RetryPrefix.attempt (jobPhys mark visit) m s Dom (2 ^ 25) n (25 - j) fs x)
        (26 - j) g) ∨
    (i' = i + 1 ∧ j' = j + 1 ∧
      RetryPrefix.Next (25 - j)
        (RetryPrefix.attempt (jobPhys mark visit) m s Dom (2 ^ 25) n (25 - j) fs x)
        (25 - j) g ∧
      ∃ p st, selectPhys mark fs (x.2 (Refresh.pos (2 ^ 25) n)) = some p ∧
        evalWithAnswerFn (RetryPrefix.table s x)
          ((jobPhys mark visit).visit
            (nonce (baseOf s (extend Dom ∅ x.1)) (2 ^ 25) n)
            (x.2 (Refresh.pos (2 ^ 25) n)) p) = Sum.inl st ∧
        g = (p, st) :: fs) := by
  have len : 2 ^ 25 ≤ 2 ^ 64 := by decide +kernel
  have hi : i < 2 ^ 25 := active_i_lt hact
  have hj : j < 15 := active_j_lt hact
  have hn : remFuel i < 2 ^ 25 := remFuel_lt hi
  obtain ⟨base, cur⟩ := table_current (s := s) (m := m) loaded len hn x
  generalize hd : capAttempt (capDriver (jobPhys mark visit) m s) s Dom i j fs x = d at next
  cases next with
  | skip _ =>
    left
    have hatt : RetryPrefix.attempt (jobPhys mark visit) m s Dom (2 ^ 25) (remFuel i) (25 - j) fs x =
        .skip g := by
      rw [← capAttempt_eq_attempt (jobPhys mark visit) m s Dom i j (25 - j) fs x]
      exact hd
    have e : Uniform2752.Loop.step (jobPhys mark visit) m (baseOf s (RetryPrefix.table s x))
        (2 ^ 25) (RetryPrefix.table s x) (remFuel i) fs = .skip g := hatt
    obtain ⟨hs, hg⟩ := step_skip_sel _ _ _ _ _ _ _ _ e
    rw [cur] at hs
    have hnext : RetryPrefix.Next (25 - j)
        (RetryPrefix.attempt (jobPhys mark visit) m s Dom (2 ^ 25) (remFuel i) (25 - j) fs x)
        (26 - j) g := by
      rw [hatt, show 26 - j = (25 - j) + 1 by omega]
      exact .skip g
    exact ⟨rfl, rfl, hg, hs, hnext⟩
  | retry _ =>
    right
    have hatt : RetryPrefix.attempt (jobPhys mark visit) m s Dom (2 ^ 25) (remFuel i) (25 - j) fs x =
        .retry g := by
      rw [← capAttempt_eq_attempt (jobPhys mark visit) m s Dom i j (25 - j) fs x]
      exact hd
    have e : Uniform2752.Loop.step (jobPhys mark visit) m (baseOf s (RetryPrefix.table s x))
        (2 ^ 25) (RetryPrefix.table s x) (remFuel i) fs = .retry g := hatt
    obtain ⟨p, st, hs, hv, hg⟩ := step_retry_run _ _ _ _ _ _ _ _ e
    rw [cur] at hs
    rw [cur, base] at hv
    have hnext : RetryPrefix.Next (25 - j)
        (RetryPrefix.attempt (jobPhys mark visit) m s Dom (2 ^ 25) (remFuel i) (25 - j) fs x)
        (25 - j) g := by
      rw [hatt]
      exact .retry g
    exact ⟨rfl, rfl, hnext, p, st, hs, hv, hg⟩

theorem readyCap_next {s : MachineState} {m : Message} {mark : Digest.Mark}
    {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
    (loaded : Loaded s m) (good : RetryPrefix.Env Dom (2 ^ 25) → Prop)
    {i j i' j' : ℕ} (hact : Active i j)
    {fs g : History Digest.Place} {x : RetryPrefix.Env Dom (2 ^ 25)}
    (hr : ReadyCap s mark visit good i j fs x)
    (next : CapNext i j (capAttempt (capDriver (jobPhys mark visit) m s) s Dom i j fs x) i' j' g) :
    ReadyCap s mark visit good i' j' g x := by
  have hi : i < 2 ^ 25 := active_i_lt hact
  have hn : remFuel i < 2 ^ 25 := remFuel_lt hi
  rcases capNext_phys loaded hact x fs g next with
    ⟨hi', hj', hg, _, _⟩ | ⟨hi', hj', _, p, st, hsel, hev, hg⟩
  · subst hi'; subst hj'; subst g
    refine ⟨⟨hr.1.1, by omega⟩, ?_, hr.2.2⟩
    exact establishedPhys_mono s mark visit (r := 2 ^ 25 - i) (r' := 2 ^ 25 - (i + 1))
      (by omega) fs x hr.2.1
  · subst hi'; subst hj'; subst g
    refine ⟨⟨by simp [hr.1.1], by omega⟩, ?_, hr.2.2⟩
    have hsub : 2 ^ 25 - (i + 1) = remFuel i := by unfold remFuel; omega
    rw [hsub]
    exact (establishedPhys_cons s mark visit).2
      ⟨⟨remFuel i, le_rfl, hn, hsel, hev⟩,
        establishedPhys_mono s mark visit (r := 2 ^ 25 - i) (r' := remFuel i)
          (by unfold remFuel; omega) fs x hr.2.1⟩

/-- Moving-limit `CapAccess` structure on `RetryPrefix.Env Dom (2 ^ 25)`. -/
def capAccess (s : MachineState) (mark : Digest.Mark)
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
    (lost : OracleComp HashSpec Bool) (base : Set Dom)
    (foot : Digest.Place → Stage → Set Dom) :
    CapAccess (History Digest.Place) (RetryPrefix.Env Dom (2 ^ 25)) where
  ready := ReadyCap s mark visit (fun x => evalWithAnswerFn (extend Dom ∅ x.1) lost = false)
  free := fun i _ fs x y => Refresh.Free (lockedRun s base foot fs) (2 ^ 25 - i) x y

/-- `CapAccess.Moves` for `capDriver (jobPhys mark visit)` from `TableReach`, `Loaded`, and `VisitReads`. -/
theorem cap_moves {s : MachineState} {m : Message} {mark : Digest.Mark}
    {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
    {lost : OracleComp HashSpec Bool}
    (R : TableReach (D := Dom) s visit) (loaded : Loaded s m)
    (reads : ∀ h, evalWithAnswerFn h lost = false →
      Uniform2752.Loop.VisitReads (jobPhys mark visit) s (2 ^ 25) h) :
    (capAccess s mark visit lost R.base R.foot).Moves
      (capAttempt (capDriver (jobPhys mark visit) m s) s Dom) := by
  intro i j fs x hact hr i' j' g next _
  have hi : i < 2 ^ 25 := active_i_lt hact
  have hn : remFuel i < 2 ^ 25 := remFuel_lt hi
  have ready : ReadyCap s mark visit
      (fun z => evalWithAnswerFn (extend Dom ∅ z.1) lost = false) i j fs x := hr
  refine ⟨readyCap_next loaded _ hact ready next, fun y same => ?_⟩
  rcases capNext_phys loaded hact x fs g next with
    ⟨hi', hj', hg, _, hnext⟩ | ⟨hi', hj', hnext, p, st, _, _, hg⟩
  · subst hi'; subst hj'; subst g
    have same0 : Refresh.Free (lockedRun s R.base R.foot fs) (2 ^ 25 - (i + 1)) x y := same
    have same' : Refresh.Free (lockedRun s R.base R.foot fs) (remFuel i) x y := by
      simpa only [show 2 ^ 25 - (i + 1) = remFuel i by unfold remFuel; omega] using same0
    have hprev : Refresh.Free (lockedRun s R.base R.foot fs) (2 ^ 25 - i) x y := by
      rw [← remFuel_add_one hi]
      exact Refresh.Free.previous same' Set.Subset.rfl
    have hmove := SelectorReads.move_eq (jobPhys mark visit) R loaded hn
      (SelectorReads.prefixReads_of_visit _ hn (reads _ ready.2.2) _) hnext same'
    exact ⟨hprev, hmove⟩
  · subst hi'; subst hj'; subst g
    have same0 : Refresh.Free (lockedRun s R.base R.foot ((p, st) :: fs)) (2 ^ 25 - (i + 1)) x y := same
    have same' : Refresh.Free (lockedRun s R.base R.foot ((p, st) :: fs)) (remFuel i) x y := by
      simpa only [show 2 ^ 25 - (i + 1) = remFuel i by unfold remFuel; omega] using same0
    have grown : lockedRun s R.base R.foot fs ⊆ lockedRun s R.base R.foot ((p, st) :: fs) := by
      intro d hd
      rcases (Set.mem_union _ _ _).1 hd with h | ⟨f, hf, hd'⟩
      · exact Set.mem_union_left _ h
      · exact mem_lockedRun_foot R.base R.foot (List.mem_cons_of_mem _ hf) hd'
    have hprev : Refresh.Free (lockedRun s R.base R.foot fs) (2 ^ 25 - i) x y := by
      rw [← remFuel_add_one hi]
      exact Refresh.Free.previous same' grown
    have hmove := SelectorReads.move_eq (jobPhys mark visit) R loaded hn
      (SelectorReads.prefixReads_of_visit _ hn (reads _ ready.2.2) _) hnext same'
    exact ⟨hprev, hmove⟩

end PrefixMoves

/-! ### 4. Frame skip rate (`≤ u` for `j < 15`) and `CapAccess.Rates ... u v` -/

section PrefixRates

variable {Out : Type} {s : MachineState} {m : Message} {Dom : Finset Query}
  {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
  {lost : OracleComp HashSpec Bool}

private theorem skipped_frame_phys {M n : ℕ} [NeZero M] (fs : History Digest.Place)
    (locked : Set Dom) (x : RetryPrefix.Env Dom M) (a : BitVec 256) (w : Dom → BitVec 256) :
    skipped (Refresh.frame (jobPhys mark visit) s n fs locked x (a, w)) =
      if selectPhys mark fs a = none then 1 else 0 := by
  simp only [Refresh.frame, Refresh.attempt, Refresh.current, jobPhys]
  cases e : selectPhys mark fs a with
  | none => simp [skipped]
  | some p =>
    try simp only []
    split <;> simp [skipped]

/-- On any history with fewer than `15` failed payments, the expected skip indicator on the
comparison frame is bounded by `u = 1 - 123456 / 10 ^ 10`. -/
theorem skip_frame_cap {n : ℕ} (fs : History Digest.Place) (hj : fs.length < 15)
    (locked : Set Dom) (x : RetryPrefix.Env Dom (2 ^ 25)) :
    (𝔼 o : Refresh.Fresh Dom,
      (skipped (Refresh.frame (jobPhys mark visit) s n fs locked x o) : ℝ)) ≤ (u : ℝ) := by
  have hs : pr (fun a => selectPhys mark fs a = none) ≤
      ((1 - Digest.acceptance + fs.length * Digest.lastMax : ℚ) : ℝ) := by
    refine le_trans ?_ (PhysSelect.skip_le mark fs)
    apply pr_mono
    intro a h
    unfold selectPhys at h
    unfold PhysSelect.kind
    cases ha : Digest.pick mark a with
    | none => rfl
    | some p =>
      by_cases ex : PhysSelect.excluded fs p
      · simp [PhysSelect.kindOf, ex]
      · simp [ha, Option.filter, ex] at h
  have hcap : 1 - Digest.acceptance + fs.length * Digest.lastMax ≤ u :=
    skip_rate_le_u hj
  refine le_trans (le_of_eq ?_) (hs.trans (Rat.cast_le.mpr hcap))
  rw [← Finset.univ_product_univ, Finset.expect_product]
  unfold pr
  refine Finset.expect_congr rfl fun a _ => ?_
  simp only [skipped_frame_phys, Fintype.expect_const]
  by_cases ha : selectPhys mark fs a = none <;> simp [ha]

/-- Active comparison-frame retry ceiling against `v = 98704 / 10 ^ 18`. -/
def CapFrameRate (s : MachineState) (mark : Digest.Mark)
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
    (lost : OracleComp HashSpec Bool) (base : Set Dom)
    (foot : Digest.Place → Stage → Set Dom) : Prop :=
  ∀ i j fs (x : RetryPrefix.Env Dom (2 ^ 25)),
    Active i j →
    ReadyCap s mark visit (fun z => evalWithAnswerFn (extend Dom ∅ z.1) lost = false) i j fs x →
    (𝔼 o : Refresh.Fresh Dom,
      retried (Refresh.frame (jobPhys mark visit) s (remFuel i) fs
        (lockedRun s base foot fs) x o)) ≤ v

/-- Produce `(capAccess ...).Rates (capAttempt (capDriver (jobPhys mark visit) m s) s Dom) u v`
from `TableReach`, `Loaded`, `VisitReads`, `inBase`, and `CapFrameRate`. -/
theorem cap_rates (R : TableReach (D := Dom) s visit) (loaded : Loaded s m)
    (reads : ∀ h, evalWithAnswerFn h lost = false →
      Uniform2752.Loop.VisitReads (jobPhys mark visit) s (2 ^ 25) h)
    (inBase : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
      ∀ hq : q ∈ Dom, (⟨q, hq⟩ : Dom) ∈ R.base)
    (rate : CapFrameRate s mark visit lost R.base R.foot) :
    (capAccess s mark visit lost R.base R.foot).Rates
      (capAttempt (capDriver (jobPhys mark visit) m s) s Dom) u v := by
  let keep := SelectorReads.keep (jobPhys mark visit) R
  have safe (fs : History Digest.Place) : ∀ a, lockedRun s R.base R.foot fs ⊆ keep fs a :=
    fun _ _ hd => Set.mem_union_left _ hd
  refine cap_resample (Ω := Refresh.Fresh Dom)
    (fun i _ fs x o => Refresh.refresh (keep fs) (remFuel i) x o)
    (fun i _ _ fs G => Refresh.refreshMean (keep fs) (remFuel i) G)
    (fun i j hact fs x _ o => by
      have hi : i < 2 ^ 25 := active_i_lt hact
      show Refresh.Free (lockedRun s R.base R.foot fs) (2 ^ 25 - i) x
        (Refresh.refresh (keep fs) (remFuel i) x o)
      rw [← remFuel_add_one hi]
      exact Refresh.refreshFree (safe fs) (remFuel i) x o)
    ?_
  intro i j hact fs x hr
  have hi : i < 2 ^ 25 := active_i_lt hact
  have hn : remFuel i < 2 ^ 25 := remFuel_lt hi
  have ready : ReadyCap s mark visit
      (fun z => evalWithAnswerFn (extend Dom ∅ z.1) lost = false) i j fs x := hr
  let L := lockedRun s R.base R.foot fs
  have eq (o : Refresh.Fresh Dom) :
      capAttempt (capDriver (jobPhys mark visit) m s) s Dom i j fs
        (Refresh.refresh (keep fs) (remFuel i) x o) =
        Refresh.frame (jobPhys mark visit) s (remFuel i) fs L x o := by
    let z := Refresh.refresh (fun _ => L) (remFuel i) x o
    have same : Refresh.Free L (remFuel i + 1) x z :=
      Refresh.refreshFree (fun _ => Set.Subset.rfl) (remFuel i) x o
    have e : evalWithAnswerFn (extend Dom ∅ x.1) lost =
        evalWithAnswerFn (extend Dom ∅ z.1) lost :=
      eval_on_footprint lost (fun q hq =>
        (same.extend_eq (fun hq' => Set.mem_union_left _ (Set.mem_union_left _
          (inBase q hq hq')))).symm)
    change RetryPrefix.attempt (jobPhys mark visit) m s Dom (2 ^ 25) (remFuel i) (25 - j) fs
      (Refresh.refresh (keep fs) (remFuel i) x o) =
      Refresh.frame (jobPhys mark visit) s (remFuel i) fs L x o
    exact SelectorReads.refresh_eq (jobPhys mark visit) R o loaded hn
      (SelectorReads.prefixReads_of_visit _ hn (reads _ (e.symm.trans ready.2.2)) _)
  constructor
  · refine le_trans (le_of_eq ?_)
      (skip_frame_cap (s := s) (mark := mark) (visit := visit) (n := remFuel i)
        fs (readyCap_length hact ready) L x)
    exact Finset.expect_congr rfl fun o _ => congrArg (fun d => (skipped d : ℝ)) (eq o)
  · refine le_trans (le_of_eq ?_) (Rat.cast_le.mpr (rate i j fs x hact ready))
    rw [← FreshRetry.frame_mean]
    exact Finset.expect_congr rfl fun o _ => congrArg (fun d => (retried d : ℝ)) (eq o)

end PrefixRates

/-! ### 5. Capped row consumer (`CapRowInput` → `CapFrameRate`) -/

section CapRows

variable {Dom : Finset Query} {O Out : Type} {s : MachineState} {mark : Digest.Mark}
  {S : Salt → BitVec 256 → Stages O Out}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
  {lost : OracleComp HashSpec Bool} {C : Set Dom} {R : ℕ → Digest.Place → Set Dom}

/-- Stage `i` lies in the un-replayed fresh tail of `p` relative to `fs`. -/
def eligible (fs : History Digest.Place) (p : Digest.Place) (i : Fin 4) : Prop :=
  ∀ j, PhysSelect.stratum fs p = some j → i.val ≤ j

/-- Subtype placement of a coordinate subset `J : Set Dom`. -/
def placeSub (J : Set Dom) : Placement Dom J :=
  ⟨fun _ => Function.Embedding.subtype _, fun _ _ _ => rfl⟩

/-- Physical selection acceptance rate ceiling `≤ 1320465 / 10 ^ 11`. -/
theorem acceptance_phys (mark : Digest.Mark) (fs : History Digest.Place) :
    pr (fun a => ∃ p, selectPhys mark fs a = some p) ≤ ((1320465 / 10 ^ 11 : ℚ) : ℝ) := by
  refine le_trans ?_ (Rat.cast_le.mpr Digest.caps.1)
  rw [← Digest.accepted mark]
  apply pr_mono
  rintro a ⟨p, h⟩
  exact ⟨p, (selectPhys_some h).1, trivial⟩

/-- Stage `stIdx` failure predicate on an outside table `y : Dom → Ans` at step `n`. -/
def failedAt (s : MachineState) (S : Salt → BitVec 256 → Stages O Out) (n : ℕ)
    (x : RetryPrefix.Env Dom (2 ^ 25)) (a : BitVec 256) (p : Digest.Place) (stIdx : Fin 4)
    (y : Dom → Ans) : Prop :=
  let sa := nonce (baseOf s (extend Dom ∅ y)) (2 ^ 25) n
  let env : RetryPrefix.Env Dom (2 ^ 25) := (y, Function.update x.2 (Refresh.pos (2 ^ 25) n) a)
  ∃ st, idx st = stIdx.val ∧ (S sa a).outcome (Refresh.prefixHash s n env) p = Sum.inl st

/-- Image-level row input for the capped log signer: `ReplayFacts`, `RegionsApart`,
`C`/seed disjointness, and one `CappedFirstPass` per active stage `stIdx` in the fresh tail. -/
structure CapRowInput (s : MachineState) (mark : Digest.Mark)
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
    (S : Salt → BitVec 256 → Stages O Out) (lost : OracleComp HashSpec Bool)
    (C : Set Dom) (R : ℕ → Digest.Place → Set Dom) where
  replay : ReplayFacts s visit S C R
  apart : RegionsApart R
  common : ∀ k p, Disjoint (R k p) C
  seedOff : ∀ k p d, d ∈ R k p → d.val ≠ seed s
  first : ∀ (i j : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env Dom (2 ^ 25)),
    Active i j →
    ReadyCap s mark visit (fun z => evalWithAnswerFn (extend Dom ∅ z.1) lost = false) i j fs x →
    ∀ a p, selectPhys mark fs a = some p →
    ∀ stIdx : Fin 4, eligible fs p stIdx → ∀ w : Dom → Ans,
      CappedFirstPass stIdx.val (R stIdx.val p) (fun y =>
        failedAt s S (remFuel i) x a p stIdx ((placeSub (R stIdx.val p)).install
          (Refresh.paint (lockedRun s C (footPhys C R) fs) x.1 w) y))

/-- Build `CapRowInput` from a `CappedFirstPass` stated for arbitrary `n < 2 ^ 25` and `ReadyPhys`. -/
def CapRowInput.ofReadyPhys
    (replay : ReplayFacts s visit S C R)
    (apart : RegionsApart R)
    (common : ∀ k p, Disjoint (R k p) C)
    (seedOff : ∀ k p d, d ∈ R k p → d.val ≠ seed s)
    (first : ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env Dom (2 ^ 25)),
      ReadyPhys s mark visit (fun z => evalWithAnswerFn (extend Dom ∅ z.1) lost = false)
        (n + 1) (k + 1) fs x →
      ∀ a p, selectPhys mark fs a = some p →
      ∀ stIdx : Fin 4, eligible fs p stIdx → ∀ w : Dom → Ans,
        CappedFirstPass stIdx.val (R stIdx.val p) (fun y =>
          failedAt s S n x a p stIdx ((placeSub (R stIdx.val p)).install
            (Refresh.paint (lockedRun s C (footPhys C R) fs) x.1 w) y))) :
    CapRowInput s mark visit S lost C R where
  replay := replay
  apart := apart
  common := common
  seedOff := seedOff
  first i j fs x hact hr := first (remFuel i) (25 - j) fs x (readyCap_to_readyPhys hact hr)

/-- Main capped row-rate theorem: `CapRowInput` implies `CapFrameRate ... ≤ v`. -/
theorem CapRowInput.bound (e : CapRowInput s mark visit S lost C R) :
    CapFrameRate s mark visit lost C (footPhys C R) := by
  intro i j fs x hact hr
  let n := remFuel i
  let L := lockedRun s C (footPhys C R) fs
  let frame := fun o : BitVec 256 × (Dom → Ans) =>
    Refresh.frame (jobPhys mark visit) s n fs L x o
  refine cap_frame_le_rat (selectPhys mark fs) (acceptance_phys mark fs) frame ?_ ?_
  · intro a w hret
    obtain ⟨p, _, hit, _⟩ := frame_retry s mark visit hret
    exact ⟨p, hit⟩
  · intro a p hit
    have hrPhys : ReadyPhys s mark visit
        (fun z => evalWithAnswerFn (extend Dom ∅ z.1) lost = false)
        (n + 1) ((25 - j) + 1) fs x :=
      readyCap_to_readyPhys hact hr
    let event : Fin 4 → (Dom → Ans) → Prop := fun stIdx w =>
      eligible fs p stIdx ∧ failedAt s S n x a p stIdx (Refresh.paint L x.1 w)
    refine CapFour.le ⟨event, ?_, ?_⟩
    · intro w hret
      obtain ⟨q, st, hq, ev⟩ := frame_retry s mark visit hret
      have hqp : q = p := Option.some.inj (hq.symm.trans hit)
      subst q
      rw [e.replay.compose, Stages.compose_eval] at ev
      have hactive : eligible fs p ⟨idx st, by cases st <;> decide⟩ :=
        fun _ hj => shared_fails_low e.replay hrPhys hit hj _ w ev
      have hmem : event ⟨idx st, by cases st <;> decide⟩ w :=
        ⟨hactive, ⟨st, rfl, ev⟩⟩
      cases st
      · exact .inl hmem
      · exact .inr (.inl hmem)
      · exact .inr (.inr (.inl hmem))
      · exact .inr (.inr (.inr hmem))
    · intro stIdx
      by_cases ok : eligible fs p stIdx
      · have dis := tail_unlocked s e.apart e.common e.seedOff hit (k := stIdx.val) ok
        let ins : CapInside L x.1 stIdx (failedAt s S n x a p stIdx) :=
          { Site := R stIdx.val p
            finite := inferInstance
            eq := inferInstance
            place := placeSub (R stIdx.val p)
            away := fun _ coord => Set.disjoint_left.mp dis coord.property
            row := fun w => e.first i j fs x hact hr a p hit stIdx ok w }
        refine (pr_mono fun _ h => h.2).trans ins.bound
      · have hnone (w : Dom → Ans) : ¬ event stIdx w := fun h => ok h.1
        have hpos : (0 : ℝ) ≤ (capShare stIdx.val : ℝ) :=
          Rat.cast_nonneg.mpr (Uniform2752.CapRowBounds.capShare_nonneg stIdx.val)
        simpa [pr, hnone] using hpos

end CapRows

/-! ### 6. Top-level `CapSigning` and `CostBound.joint` corollaries -/

section CapSigningAssembly

variable {Out : Type} {sub : Submission} {sk : SecretKey} {m : Message} {Dom : Finset Query}
  {lost : OracleComp HashSpec Bool} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}

local notation "entry" => (initialState sub Program.sign (sk, m))

/-- Construct `SignLogCapStop.CapSigning` at `(u, v)` for `sub`, `sk`, `m`, `lost` from
`TableReach`, `Loaded`, domain coverage, `inBase`, `VisitReads`, and `CapFrameRate`. -/
def capSigning
    (R : TableReach (D := Dom) entry visit)
    (loaded : Loaded entry m)
    (pool_in : pool entry ⊆ Dom)
    (covers : footprint (liftM (withKeyEvent lost (sub.run .sign (sk, m))) :
      OracleComp World _) ⊆ Dom)
    (sep : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
      q ∉ Set.range (message entry))
    (inBase : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
      ∀ hq : q ∈ Dom, (⟨q, hq⟩ : Dom) ∈ R.base)
    (reads : ∀ h, evalWithAnswerFn h lost = false →
      Uniform2752.Loop.VisitReads (jobPhys mark visit) entry (2 ^ 25) h)
    (rate : CapFrameRate entry mark visit lost R.base R.foot) :
    CapSigning sub sk m lost (capDriver (jobPhys mark visit) m entry) [] u v where
  domain := Dom
  pool_in := pool_in
  covers := covers
  sep := sep
  local_step := fun h hok => cap_local_loop (jobPhys mark visit) m entry loaded h (reads h hok)
  access := capAccess entry mark visit lost R.base R.foot
  ready := fun x hx =>
    readyCap_start entry mark visit (fun z => evalWithAnswerFn (extend Dom ∅ z.1) lost = false) x hx
  keep := by
    intro x _ y same q hq
    have same' : Refresh.Free (lockedRun entry R.base R.foot []) (2 ^ 25) x y := same
    exact (same'.extend_eq (fun hq' => Set.mem_union_left _
      (Set.mem_union_left _ (inBase q hq hq')))).symm
  moves := cap_moves R loaded reads
  rates := cap_rates R loaded reads inBase rate

/-- Weighted joint sign-failure bound `Pr[good key ∧ output = none] ≤ Pr[good key] * Phi(0, 0)`. -/
theorem cap_joint_weighted
    (R : TableReach (D := Dom) entry visit)
    (loaded : Loaded entry m)
    (pool_in : pool entry ⊆ Dom)
    (covers : footprint (liftM (withKeyEvent lost (sub.run .sign (sk, m))) :
      OracleComp World _) ⊆ Dom)
    (sep : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
      q ∉ Set.range (message entry))
    (inBase : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
      ∀ hq : q ∈ Dom, (⟨q, hq⟩ : Dom) ∈ R.base)
    (reads : ∀ h, evalWithAnswerFn h lost = false →
      Uniform2752.Loop.VisitReads (jobPhys mark visit) entry (2 ^ 25) h)
    (rate : CapFrameRate entry mark visit lost R.base R.foot)
    (cover : ∀ h, evalWithAnswerFn h lost = false →
      (evalWithAnswerFn h (sub.run .sign (sk, m))).output = none →
      stopped (capDriver (jobPhys mark visit) m entry) 0 0 [] h = 1) :
    Pr[fun r => r.1 = false ∧ r.2.output = none |
      withRandomOracle (CostBound.joint lost (sub.run .sign (sk, m)))] ≤
      Pr[fun b => b = false | withRandomOracle lost] * ENNReal.ofReal (PhiR 0 0) :=
  (capSigning R loaded pool_in covers sep inBase reads rate).joint le_rfl le_rfl cover

/-- Strict `< (58 / 10000) / 2 ^ 395` joint sign-failure bound against `CostBound.joint`. -/
theorem cap_joint_lt
    (R : TableReach (D := Dom) entry visit)
    (loaded : Loaded entry m)
    (pool_in : pool entry ⊆ Dom)
    (covers : footprint (liftM (withKeyEvent lost (sub.run .sign (sk, m))) :
      OracleComp World _) ⊆ Dom)
    (sep : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
      q ∉ Set.range (message entry))
    (inBase : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
      ∀ hq : q ∈ Dom, (⟨q, hq⟩ : Dom) ∈ R.base)
    (reads : ∀ h, evalWithAnswerFn h lost = false →
      Uniform2752.Loop.VisitReads (jobPhys mark visit) entry (2 ^ 25) h)
    (rate : CapFrameRate entry mark visit lost R.base R.foot)
    (cover : ∀ h, evalWithAnswerFn h lost = false →
      (evalWithAnswerFn h (sub.run .sign (sk, m))).output = none →
      stopped (capDriver (jobPhys mark visit) m entry) 0 0 [] h = 1) :
    Pr[fun r => r.1 = false ∧ r.2.output = none |
      withRandomOracle (CostBound.joint lost (sub.run .sign (sk, m)))] <
      (58 / 10000 : ENNReal) / 2 ^ 395 :=
  (capSigning R loaded pool_in covers sep inBase reads rate).joint_lt le_rfl le_rfl cover

/-- Variant of `cap_joint_lt` phrased directly in terms of `gaveUpCap (jobPhys mark visit)`. -/
theorem cap_joint_lt_of_gaveUpCap
    (R : TableReach (D := Dom) entry visit)
    (loaded : Loaded entry m)
    (pool_in : pool entry ⊆ Dom)
    (covers : footprint (liftM (withKeyEvent lost (sub.run .sign (sk, m))) :
      OracleComp World _) ⊆ Dom)
    (sep : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
      q ∉ Set.range (message entry))
    (inBase : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
      ∀ hq : q ∈ Dom, (⟨q, hq⟩ : Dom) ∈ R.base)
    (reads : ∀ h, evalWithAnswerFn h lost = false →
      Uniform2752.Loop.VisitReads (jobPhys mark visit) entry (2 ^ 25) h)
    (rate : CapFrameRate entry mark visit lost R.base R.foot)
    (cover : ∀ h, evalWithAnswerFn h lost = false →
      (evalWithAnswerFn h (sub.run .sign (sk, m))).output = none →
      gaveUpCap (jobPhys mark visit) m entry h = true) :
    Pr[fun r => r.1 = false ∧ r.2.output = none |
      withRandomOracle (CostBound.joint lost (sub.run .sign (sk, m)))] <
      (58 / 10000 : ENNReal) / 2 ^ 395 :=
  cap_joint_lt R loaded pool_in covers sep inBase reads rate
    (fun h hok hnone => (gaveUpCap_iff_stopped (jobPhys mark visit) m entry h).mp (cover h hok hnone))

/-- Assemble `Assembly2752.FailureEvidence` across all `(sk, m)` from `CapSigning` and `eK ≤ 2047 / 2 ^ 139`. -/
theorem cap_failures
    {model : ∀ sk : SecretKey, AverageSign (fun m => sub.run .sign (sk, m))}
    {lostOf : SecretKey → OracleComp HashSpec Bool} {eK : ENNReal}
    (perMsg : ∀ sk m,
      Pr[fun r => r.1 = false ∧ r.2.output = none |
        withRandomOracle (CostBound.joint (lostOf sk) (sub.run .sign (sk, m)))] <
        (58 / 10000 : ENNReal) / 2 ^ 395)
    (hK : eK ≤ (2047 : ENNReal) / 2 ^ 139) :
    FailureEvidence sub model lostOf eK :=
  failures_of_cap_tail (fun sk m => (perMsg sk m).le) hK

/-! ### 7. Image-free mark-conditioning sum (`lostMu`, `tsum` over `Digest.Mark` → `< 0.0058 / 2 ^ 395`) -/

private theorem pr_le_pointwise_ro {α β : Type} (p : OracleComp HashSpec α)
    (q : OracleComp HashSpec β) (e : α → Prop) (f : β → Prop)
    (step : ∀ h : Hash, e (evalWithAnswerFn h p) → f (evalWithAnswerFn h q)) :
    Pr[e | withRandomOracle p] ≤ Pr[f | withRandomOracle q] := by
  let T := footprint (liftM p : OracleComp World α) ∪ footprint (liftM q : OracleComp World β)
  rw [← probEvent_evalSPMF (withRandomOracle p), ← probEvent_evalSPMF (withRandomOracle q),
    withRandomOracle_eager _ T Finset.subset_union_left,
    withRandomOracle_eager _ T Finset.subset_union_right,
    probEvent_evalSPMF, probEvent_evalSPMF, probEvent_map, probEvent_map]
  apply probEvent_mono
  intro g _
  exact step (extend T ∅ g)

private theorem tsum_partition_ro {α μT : Type} (d : ProbComp α) (E : α → Prop) (g : α → μT) :
    ∑' μ : μT, Pr[fun x => E x ∧ g x = μ | d] = Pr[E | d] := by
  rw [probEvent_eq_tsum_indicator d E]
  simp_rw [probEvent_eq_tsum_indicator d (fun x => E x ∧ g x = _)]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  by_cases hE : E x
  · have hx : x ∈ ({y | E y} : Set α) := hE
    rw [tsum_eq_single (g x), Set.indicator_of_mem hx,
      Set.indicator_of_mem (show x ∈ ({y | E y ∧ g y = g x} : Set α) from ⟨hE, rfl⟩)]
    intro μ hμ
    exact Set.indicator_of_notMem (show x ∉ ({y | E y ∧ g y = μ} : Set α) from
      fun h => hμ h.2.symm) _
  · have hx : x ∉ ({y | E y} : Set α) := hE
    rw [Set.indicator_of_notMem hx]
    exact (tsum_congr fun μ => Set.indicator_of_notMem
      (show x ∉ ({y | E y ∧ g y = μ} : Set α) from fun h => hE h.1) _).trans tsum_zero

/-- Key event restricted to mark `μ` (definitionally identical to `Uniform2752.GiveUp.Marks.lostMu`,
without importing concrete image binaries). -/
def capLostMu {Y : Type} (lost : OracleComp HashSpec Bool) (K : OracleComp HashSpec Y)
    (μOf : Y → Digest.Mark) (μ : Digest.Mark) : OracleComp HashSpec Bool := do
  let l ← lost
  let y ← K
  pure (l || decide (μOf y ≠ μ))

theorem eval_capLostMu {Y : Type} (lost : OracleComp HashSpec Bool) (K : OracleComp HashSpec Y)
    (μOf : Y → Digest.Mark) (μ : Digest.Mark) (h : Hash) :
    evalWithAnswerFn h (capLostMu lost K μOf μ) =
      (evalWithAnswerFn h lost || decide (μOf (evalWithAnswerFn h K) ≠ μ)) := by
  simp [capLostMu, evalWithAnswerFn_bind]

/-- Sum per-mark weighted `Phi(0, 0)` bounds over all `μ : Digest.Mark` to obtain
`Pr[good key ∧ output = none] < (58 / 10000) / 2 ^ 395` for the unconditioned `lost`. -/
theorem cap_marks_joint_lt {Y : Type}
    (K : OracleComp HashSpec Y) (μOf : Y → Digest.Mark)
    (perMark : ∀ μ : Digest.Mark,
      Pr[fun r => r.1 = false ∧ r.2.output = none |
        withRandomOracle (CostBound.joint (capLostMu lost K μOf μ) (sub.run .sign (sk, m)))] ≤
        Pr[fun b => b = false | withRandomOracle (capLostMu lost K μOf μ)] *
          ENNReal.ofReal (PhiR 0 0)) :
    Pr[fun r => r.1 = false ∧ r.2.output = none |
      withRandomOracle (CostBound.joint lost (sub.run .sign (sk, m)))] <
      (58 / 10000 : ENNReal) / 2 ^ 395 := by
  let run := sub.run .sign (sk, m)
  let P := do
    let l ← lost
    let y ← K
    let r ← run
    pure (l, y, r)
  have hP (h : Hash) : evalWithAnswerFn h P =
      (evalWithAnswerFn h lost, evalWithAnswerFn h K, evalWithAnswerFn h run) := by
    simp [P, evalWithAnswerFn_bind]
  have hJ (l : OracleComp HashSpec Bool) (h : Hash) :
      evalWithAnswerFn h (CostBound.joint l run) =
        (evalWithAnswerFn h l, evalWithAnswerFn h run) := by
    change evalWithAnswerFn h (withKeyEvent l run) = _
    simp [withKeyEvent, evalWithAnswerFn_bind]
  have hpart :
      Pr[fun r => r.1 = false ∧ r.2.output = none |
        withRandomOracle (CostBound.joint lost run)] ≤
        ∑' μ : Digest.Mark, Pr[fun r => r.1 = false ∧ r.2.output = none |
          withRandomOracle (CostBound.joint (capLostMu lost K μOf μ) run)] := by
    calc Pr[fun r => r.1 = false ∧ r.2.output = none |
            withRandomOracle (CostBound.joint lost run)]
        ≤ Pr[fun x => x.1 = false ∧ x.2.2.output = none | withRandomOracle P] :=
          pr_le_pointwise_ro _ _ _ _ fun h e => by rw [hJ] at e; rw [hP]; exact e
      _ = ∑' μ : Digest.Mark, Pr[fun x => (x.1 = false ∧ x.2.2.output = none) ∧
            μOf x.2.1 = μ | withRandomOracle P] := (tsum_partition_ro _ _ _).symm
      _ ≤ _ := by
          refine ENNReal.tsum_le_tsum fun μ => pr_le_pointwise_ro _ _ _ _ fun h e => ?_
          rw [hP] at e
          rw [hJ, eval_capLostMu]
          obtain ⟨⟨hl, hb⟩, hm⟩ := e
          simp only at hl hb hm
          simp [hl, hm, hb]
  have hgood :
      ∑' μ : Digest.Mark, Pr[fun b => b = false |
        withRandomOracle (capLostMu lost K μOf μ)] ≤ 1 := by
    let Q : OracleComp HashSpec (Bool × Y) := do
      let l ← lost
      let y ← K
      pure (l, y)
    have hQ (h : Hash) : evalWithAnswerFn h Q =
        (evalWithAnswerFn h lost, evalWithAnswerFn h K) := by
      simp [Q, evalWithAnswerFn_bind]
    calc ∑' μ : Digest.Mark, Pr[fun b => b = false |
            withRandomOracle (capLostMu lost K μOf μ)]
        ≤ ∑' μ : Digest.Mark, Pr[fun x => x.1 = false ∧ μOf x.2 = μ | withRandomOracle Q] := by
          refine ENNReal.tsum_le_tsum fun μ => pr_le_pointwise_ro _ _ _ _ fun h e => ?_
          rw [eval_capLostMu] at e
          rw [hQ]
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not] at e
          exact e
      _ = Pr[fun x => x.1 = false | withRandomOracle Q] := tsum_partition_ro _ _ _
      _ ≤ 1 := probEvent_le_one
  have hle :
      Pr[fun r => r.1 = false ∧ r.2.output = none |
        withRandomOracle (CostBound.joint lost run)] ≤ ENNReal.ofReal (PhiR 0 0) := by
    calc Pr[fun r => r.1 = false ∧ r.2.output = none |
            withRandomOracle (CostBound.joint lost run)]
        ≤ ∑' μ : Digest.Mark, Pr[fun r => r.1 = false ∧ r.2.output = none |
            withRandomOracle (CostBound.joint (capLostMu lost K μOf μ) run)] := hpart
      _ ≤ ∑' μ : Digest.Mark, Pr[fun b => b = false |
            withRandomOracle (capLostMu lost K μOf μ)] * ENNReal.ofReal (PhiR 0 0) :=
          ENNReal.tsum_le_tsum perMark
      _ = (∑' μ : Digest.Mark, Pr[fun b => b = false |
            withRandomOracle (capLostMu lost K μOf μ)]) * ENNReal.ofReal (PhiR 0 0) :=
          ENNReal.tsum_mul_right
      _ ≤ ENNReal.ofReal (PhiR 0 0) := mul_le_of_le_one_left' hgood
  exact hle.trans_lt PhiR_zero_lt_ennreal

end CapSigningAssembly

#print axioms isSkip_eq_skipped
#print axioms isRetry_eq_retried
#print axioms cap_resample
#print axioms active_iff_limit
#print axioms active_of_live_counters
#print axioms nonce_remFuel
#print axioms loopCap_isNone_iff_runCap
#print axioms gaveUpCap_iff_stopped
#print axioms cap_local_loop
#print axioms readyCap_start
#print axioms readyCap_length
#print axioms readyCap_to_readyPhys
#print axioms capNext_phys
#print axioms readyCap_next
#print axioms cap_moves
#print axioms skip_frame_cap
#print axioms cap_rates
#print axioms acceptance_phys
#print axioms CapRowInput.bound
#print axioms capSigning
#print axioms cap_joint_weighted
#print axioms cap_joint_lt
#print axioms cap_joint_lt_of_gaveUpCap
#print axioms cap_failures
#print axioms eval_capLostMu
#print axioms cap_marks_joint_lt

end
end Uniform2752.GiveUp.Phys.LogCapPrefix
