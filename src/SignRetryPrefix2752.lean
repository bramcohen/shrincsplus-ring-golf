import RetryPrefixEvent2752
import Uniform2752LoopTape
import SignVisitRun

/-! Section 3.2. The actual joint sign failure event, with the eligible
key indicator as the initial prefix weight. Rates are averaged over
the environment, including the outside table. -/

namespace Uniform2752.RetryPrefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleComp.EvalDist
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.U2752 Alias29.U2752.SignLoop Alias29.Images.StartupGuard
open Uniform2752.Loop (Job History)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint stream seed message index

variable {Pl Out : Type} {D : Finset Query} {fuel slots : ℕ}

/-- Eligibility is determined by the submitted key event. Preserving its
query answers under the first refresh suffices to keep the initial weight. -/
theorem key_prefix (s : MachineState) (lost : OracleComp HashSpec Bool)
    {a : Access (History Pl) (Env D fuel)}
    (sep : ∀ q ∈ footprint (liftM lost : OracleComp World Bool), q ∉ Set.range (message s))
    (ready : ∀ x, evalWithAnswerFn (extend D ∅ x.1) lost = false → a.ready fuel slots [] x)
    (keep : ∀ x, evalWithAnswerFn (extend D ∅ x.1) lost = false →
      ∀ y, a.free fuel slots [] x y →
      ∀ q ∈ footprint (liftM lost : OracleComp World Bool), extend D ∅ x.1 q = extend D ∅ y.1 q) :
    a.Prefix fuel slots [] (initial s (fun h => evalWithAnswerFn h lost = false)) := by
  have value (x : Env D fuel) :
      initial s (fun h => evalWithAnswerFn h lost = false) x =
        if evalWithAnswerFn (extend D ∅ x.1) lost = false then (1 : ℝ) else 0 := by
    simp only [initial, Loop.hide_key s lost sep]
  constructor
  · intro x
    rw [value]
    split <;> simp
  intro x nz
  have ok : evalWithAnswerFn (extend D ∅ x.1) lost = false := by
    by_contra no
    exact nz ((value x).trans (if_neg no))
  refine ⟨ready x ok, fun y hy => ?_⟩
  rw [value, value, eval_on_footprint lost (keep x ok y hy)]

variable {sub : Submission} {sk : SecretKey} {m : Message} {lost : OracleComp HashSpec Bool}
    {J : Job Pl Out} {p : Plan} {r : Registers}
local notation "entry" => (initialState sub Program.sign (sk,m))

/-- Statistical inputs for one message. The table may also cover
additional queries. The two inequalities in `Access.Rates` can be
obtained together by `Access.resample` from local refresh estimates. -/
structure Signing (sub : Submission) (sk : SecretKey) (m : Message)
    (lost : OracleComp HashSpec Bool) (J : Job Pl Out) (fuel slots : ℕ) where
  domain : Finset Query
  pool_in : pool (initialState sub .sign (sk,m)) ⊆ domain
  covers : footprint (liftM (withKeyEvent lost (sub.run .sign (sk,m))) : OracleComp World _) ⊆ domain
  sep : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
    q ∉ Set.range (message (initialState sub .sign (sk,m)))
  reads : ∀ h, evalWithAnswerFn h lost = false →
    Loop.VisitReads J (initialState sub .sign (sk,m)) fuel h
  access : Access (History Pl) (Env domain fuel)
  ready : ∀ x, evalWithAnswerFn (extend domain ∅ x.1) lost = false → access.ready fuel slots [] x
  keep : ∀ x, evalWithAnswerFn (extend domain ∅ x.1) lost = false →
    ∀ y, access.free fuel slots [] x y →
    ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
      extend domain ∅ x.1 q = extend domain ∅ y.1 q
  moves : access.Moves (attempt J m (initialState sub .sign (sk,m)) domain fuel) fuel slots
  rates : access.Rates (attempt J m (initialState sub .sign (sk,m)) domain fuel) fuel slots
    (1 - 1/120000) (1/10^10)

private theorem key_projection {α : Type} (p : OracleComp HashSpec α) :
    Pr[fun z => z.1 = false | withRandomOracle (withKeyEvent lost p)] =
      Pr[fun b => b = false | withRandomOracle lost] := by
  let T := footprint (liftM (withKeyEvent lost p) : OracleComp World _) ∪
    footprint (liftM lost : OracleComp World Bool)
  rw [← probEvent_evalSPMF (withRandomOracle (withKeyEvent lost p)),
    ← probEvent_evalSPMF (withRandomOracle lost),
    withRandomOracle_eager _ T Finset.subset_union_left,
    withRandomOracle_eager _ T Finset.subset_union_right,
    probEvent_evalSPMF, probEvent_evalSPMF, probEvent_map, probEvent_map]
  simp only [Function.comp_def, withKeyEvent, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

/-- Hiding the message family and adding the tape preserve the actual
good-key probability. The footprint of the joint experiment suffices. -/
theorem Signing.key_mass (frame : Signing sub sk m lost J fuel slots) :
    ENNReal.ofReal (𝔼 x : Env frame.domain fuel,
      initial entry (fun h => evalWithAnswerFn h lost = false) x) =
      Pr[fun b => b = false | withRandomOracle lost] := by
  rw [← key_projection (sub.run .sign (sk,m)),
    ← probEvent_evalSPMF (withRandomOracle (withKeyEvent lost (sub.run .sign (sk,m)))),
    withRandomOracle_eager _ frame.domain frame.covers,
    probEvent_evalSPMF, probEvent_map, table_probability]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp only [initial, Loop.hide_key entry lost frame.sep, Fintype.expect_const,
    Function.comp_apply, withKeyEvent, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

/-- A key event of probability less than one rules out an empty
starting invariant. -/
theorem Signing.good_ready (frame : Signing sub sk m lost J fuel slots)
    (small : Pr[fun b => b = true | withRandomOracle lost] < 1) :
    ∃ x, evalWithAnswerFn (extend frame.domain ∅ x.1) lost = false ∧
      frame.access.ready fuel slots [] x := by
  by_contra no
  have allZero (x : Env frame.domain fuel) :
      initial entry (fun h => evalWithAnswerFn h lost = false) x = 0 := by
    have bad : ¬evalWithAnswerFn (extend frame.domain ∅ x.1) lost = false :=
      fun ok => no ⟨x, ok, frame.ready x ok⟩
    simp only [initial, Loop.hide_key entry lost frame.sep, if_neg bad]
  have zero := frame.key_mass
  simp only [allZero, Fintype.expect_const, ENNReal.ofReal_zero] at zero
  have full := probEvent_compl (withRandomOracle lost) (fun b => b = true)
  simp only [Bool.not_eq_true, ← zero, add_zero, probFailure_eq_zero, tsub_zero] at full
  exact (ne_of_lt small) full

/-- Apply the prefix recurrence to the joint event. The loader and
read conditions identify the sampled visit. Only the actual sign run
outside the key event needs to imply loop exhaustion. -/
theorem Signing.joint (frame : Signing sub sk m lost J fuel slots)
    (load : Loop.Loaded entry m) (len : fuel ≤ 2^64)
    (cover : ∀ h, evalWithAnswerFn h lost = false →
      (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none →
      gaveUp J m entry fuel slots h = true) :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent lost (sub.run .sign (sk,m)))] ≤
      Pr[fun b => b = false | withRandomOracle lost] *
        ENNReal.ofReal (RetryH.H (1 - 1/120000) (1/10^10) fuel slots : ℝ) := by
  have hu : (0 : ℚ) ≤ 1 - 1/120000 := by norm_num
  have hv : (0 : ℚ) ≤ 1/10^10 := by norm_num
  refine (event_le J m entry _ _ (fun h => evalWithAnswerFn h lost = false)
    frame.pool_in frame.covers len ?_ ?_ frame.moves frame.rates hu hv
    (key_prefix entry lost frame.sep frame.ready frame.keep)).trans_eq ?_
  · intro h ok
    rw [Loop.hide_key entry lost frame.sep] at ok
    exact Loop.local_loop J m entry len (Loop.message_eq load) h (frame.reads h ok)
  · intro h event
    simp only [withKeyEvent, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at event
    exact ⟨(Loop.hide_key entry lost frame.sep h).trans event.1, cover h event.1 event.2⟩
  · rw [ENNReal.ofReal_mul' (Rat.cast_nonneg.mpr (RetryH.H_nonneg hu hv fuel slots)),
      frame.key_mass]

private theorem frame_tail {w : ENNReal} (hw : w ≤ 1) :
    w * ENNReal.ofReal (RetryH.H (1 - 1/120000) (1/10^10) (2^25) 26 : ℝ) ≤
      (1 : ENNReal) / 2^395 := by
  have h : (RetryH.H (1 - 1/120000) (1/10^10) (2^25) 26 : ℝ) ≤
      ((1/2^395 : ℚ) : ℝ) :=
    Rat.cast_le.mpr (RetryH.tail _ _ (by norm_num) le_rfl (by norm_num) le_rfl)
  refine (mul_le_of_le_one_left' hw).trans ((ENNReal.ofReal_le_ofReal h).trans_eq ?_)
  norm_num [ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow]

section
variable (frame : Signing sub sk m lost J (2^25) 26)
    (key : sub.layout.secretKey = 0) (addr : sub.layout.message = 48)
    (valid : LayoutValid sub.layout sub.sizes (sub.image .sign))
    (small : (sub.image .sign).byteSize < MAX_PROGRAM_BYTES)
include frame key addr valid small

/-- Use the visit simulation and a separate checked cycle plan. -/
theorem Signing.sign_failure_le
    (sim : ∀ h, evalWithAnswerFn h lost = false →
      Machine.Simulates (sub.image .sign) h r (2^25) 26 (driver J m entry (2^25) h) [] entry)
    (paid : Checked sub p r (2^25) 26) (room : p.cycles (2^25) 26 < CYCLE_LIMIT) :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent lost (sub.run .sign (sk,m)))] ≤
      (1 : ENNReal) / 2^395 := by
  refine (frame.joint (initial_inputs sub sk m key addr valid small).message
    (by decide) ?_).trans (frame_tail probEvent_le_one)
  intro h ok failed
  exact Loop.sign_failure_gaveUp J sk m h (sim h ok) paid (by decide) room failed

/-- The counter path already includes termination at the stated price,
so it suffices to give that path outside the shared key event. -/
theorem Signing.run_failure_le
    (run : ∀ h, evalWithAnswerFn h lost = false →
      Counter.Run (sub.image .sign) h p (2^25) 26 (driver J m entry (2^25) h) [] entry)
    (room : p.cycles (2^25) 26 < CYCLE_LIMIT) :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent lost (sub.run .sign (sk,m)))] ≤
      (1 : ENNReal) / 2^395 := by
  refine (frame.joint (initial_inputs sub sk m key addr valid small).message
    (by decide) ?_).trans (frame_tail probEvent_le_one)
  intro h ok failed
  exact (Counter.Run.loop_iff (sub := sub) (J := J) (run h ok) room).mp failed
end

#print axioms key_prefix
#print axioms Signing.key_mass
#print axioms Signing.good_ready
#print axioms Signing.joint
#print axioms Signing.sign_failure_le
#print axioms Signing.run_failure_le
end
end Uniform2752.RetryPrefix
