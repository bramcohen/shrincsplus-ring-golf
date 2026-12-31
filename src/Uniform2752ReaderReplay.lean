import Uniform2752ReaderCharge
import Uniform2752ReaderTop
import Uniform2752ReaderService

/-! Use the same prepared tags, service and reward in Comparison and top.
The tail amount keeps the full indicator and deletes only four fees. -/
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Alias29.U2754.Digest (Answer)
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB
open Strong2754.Physical (decoderP)
open Channel

variable {q : ℕ}
namespace ServiceTag
variable (s : ServiceTag q)

/-- A terminal replay reads only signed points and the message cache. -/
theorem replay (d : Tape q) (g : Game Answer) (r : Starts) (H : DigTab) :
    let c := (erun (config g) r H (s.player d) q (2^40) emptyCore).1
    revisedExt s.policy s.pg (s.channels d) {c with otherBad := false} q =
      states s.policy.x ((s.channels d).responding frame H (opening (config g) r H)) s.pg q := by
  exact (s.channels d).states_from_terminal (config g) r H s.policy.x s.pg q (2^40)
    (s.safe _ (.inl rfl)) emptyCore (tinv_empty _ _ _)

def feeAtCore (d : Tape q) (c : CoreState) (i : Fin q) : ℝ≥0∞ :=
  castQ (traceChoices s.policy q d (revisedExt s.policy s.pg (s.channels d) c q)
    s.policy.initMem 0 i).rate.fee

def Four : Prop := ∀ d c (i : Fin q), i.val < 4 → s.feeAtCore d c i = castQ floorQ

def restReward (d : Tape q) : Reward ShrincsGolf.Message Answer :=
  { rewardExt s.policy s.pg d (s.channels d) with
    fee := fun c => ∑ i ∈ univ.filter (fun i : Fin q => ¬i.val < 4), s.feeAtCore d c i }

theorem readout_split (hq : 4 ≤ q) (hp : s.Four) (d : Tape q)
    (g : Game Answer) (c : CoreState) :
    readout g (rewardExt s.policy s.pg d (s.channels d)) c =
      castQ (4 * floorQ) + readout g (s.restReward d) c := by
  let z := {c with otherBad := false}
  have first : (∑ i ∈ univ.filter (fun i : Fin q => i.val < 4), s.feeAtCore d z i)
      = castQ (4 * floorQ) := by
    calc
      _ = ∑ _i : Fin 4, castQ floorQ := by
        refine sum_bij (fun i hi => (⟨i.val, (mem_filter.mp hi).2⟩ : Fin 4))
          (fun _ _ => mem_univ _) (fun i _ j _ h => Fin.ext (congrArg (fun u : Fin 4 => u.val) h)) ?_ ?_
        · intro i _
          refine ⟨⟨i.val, i.isLt.trans_le hq⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, rfl⟩
        · exact fun i hi => hp d z i (mem_filter.mp hi).2
      _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold castQ
        rw [Rat.cast_mul, ENNReal.ofReal_mul (by norm_num)]
        norm_num
  have fee : (rewardExt s.policy s.pg d (s.channels d)).fee z =
      castQ (4*floorQ) + (s.restReward d).fee z := by
    rw [← first]
    exact (sum_filter_add_sum_filter_not univ (fun i : Fin q => i.val < 4)
      (s.feeAtCore d z)).symm
  unfold readout
  dsimp only
  rw [fee, add_left_comm]
  rfl

def rest (g : Game Answer) (dd : ProbComp (Option Answer)) : ℝ≥0∞ :=
  avg (fair q) fun d => tables g dd (s.player d) q (2^40) (s.restReward d)

theorem value_split (hq : 4 ≤ q) (hp : s.Four) (g : Game Answer)
    (dd : ProbComp (Option Answer)) :
    s.value g dd = castQ (4 * floorQ) + s.rest g dd := by
  unfold value rest tables
  simp only [s.readout_split hq hp, expectedValue_add, ev_const, avg_add, avg_const]
open ReaderService
variable {sz : ShrincsGolf.Sizes} {I : Type} {j : ShrincsGolf.Query}

private theorem first_ask (x : I × Coord → Uniform2754.Menu.Label)
    (t : Raw sz Bool) (u : Service sz (I × Coord)) (i : Fin q) (hi : i.val < 4) :
    ∃ k es rel, states x u (reads j t 4) q i = some ((Raw.ask j k, es), rel) := by
  rcases i with ⟨i, lt⟩
  change i < 4 at hi
  interval_cases i <;> exact ⟨_, _, _, rfl⟩

def clocked (j : ShrincsGolf.Query) (x : I × Coord → Uniform2754.Menu.Label)
    (cls : Classifier sz I) (t : Raw sz Bool) (safe : ∀ L, permitted q L → t.Safe L)
    (base : Channel sz (I × Coord))
    (rule : History sz → ShrincsGolf.Query → Uniform2754.Compiler.View (I × Coord) →
      Option (BitVec 256)) : ServiceTag q where
  sz := sz
  Index := I
  Mem := Unit
  policy := ReaderService.policy x j cls
  pg := reads j t 4
  channels := current base rule
  timed := current_timed _ _
  safe L h := reads_safe _ _ _ (safe L h)

private theorem padding_price (hj : frame j = none) (x : I × Coord → Uniform2754.Menu.Label)
    (cls : Classifier sz I) (d : Tape q) (snaps : Fin q → Snapshot sz I) (i : Fin q)
    {k : BitVec 256 → Raw sz Bool} {es : History sz} {rel : I × Coord → Bool}
    (h : snaps i = some ((Raw.ask j k, es), rel)) :
    castQ (traceChoices (ReaderService.policy x j cls) q d snaps () 0 i).rate.fee =
      castQ floorQ := by
  have choose : (ReaderService.policy x j cls).choose = fun _ => ReaderService.act j cls := rfl
  have a (e : ℕ) : ReaderService.act j cls e (some ((Raw.ask j k, es), rel)) =
      ReaderService.blank 6 := by
    rw [ReaderService.act, hj]
    simp
  unfold traceChoices
  simp only [choose, h, a]
  rfl

theorem clocked_four (hj : frame j = none) (x : I × Coord → Uniform2754.Menu.Label)
    (cls : Classifier sz I) (t : Raw sz Bool) (safe : ∀ L, permitted q L → t.Safe L)
    (base : Channel sz (I × Coord))
    (rule : History sz → ShrincsGolf.Query → Uniform2754.Compiler.View (I × Coord) →
      Option (BitVec 256)) : (clocked j x cls t safe base rule).Four := by
  intro d c i hi
  let s := clocked j x cls t safe base rule
  let u := (s.channels d).responding frame (fun z => digestAt c z.1 z.2) (signedAt c)
  obtain ⟨k, es, rel, eq⟩ := first_ask (j := j) x t u i hi
  have h : revisedExt s.policy s.pg (s.channels d) c q i =
      some ((Raw.ask j k, es), rel) := eq
  unfold feeAtCore
  exact padding_price hj x cls d (revisedExt s.policy s.pg (s.channels d) c q) i h

end ServiceTag

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
