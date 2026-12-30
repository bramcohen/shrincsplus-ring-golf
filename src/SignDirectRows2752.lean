import SignDirectReplay2752
import SignDirectPaint2752
import Uniform2752MaskRows

namespace Uniform2752.GiveUp.DirectRows
open Uniform2752.GiveUp.Phys (frameTape)
open Uniform2752.GiveUp.DirectAverage (Inside Four)
open Uniform2752.SignRows (idx Stages)
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.Shortage (Ans)
open Short2755.Primary.RootGame.Alias29.External.Experiment (Placement)
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (History)
open Uniform2752.CarryPath (share)
open ShrincsGolfCandidate.Match Finset
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

variable {D : Finset Query} {s : MachineState} {base : Set D}
  {foot : Digest.Place → Stage → Set D} {fs : History Digest.Place}

def firstPass {J : Type} [Fintype J] [DecidableEq J] {old : D → Ans}
    {i : Fin 4} {B : (D → Ans) → Prop} (p : Placement D J) (scan : Set D)
    (sites : ∀ x j, p.pick x j ∈ scan)
    (hb : Disjoint scan base) (hs : ∀ d ∈ scan, d.val ≠ seed s)
    (hf : ∀ f ∈ fs, Disjoint scan (foot f.1 f.2))
    (fp : ∀ x, Reuse.Mask.FirstPass i.val J
      (fun v => B (p.install (Refresh.paint (lockedRun s base foot fs) old x) v))) :
    Inside (lockedRun s base foot fs) old i B where
  Site := J
  finite := inferInstance
  eq := inferInstance
  place := p
  away := by
    intro x j h
    have mem := sites (Refresh.paint (lockedRun s base foot fs) old x) j
    unfold lockedRun at h
    rcases h with (h | h) | ⟨f,hm,h⟩
    · exact Set.disjoint_left.1 hb mem h
    · exact hs _ mem h
    · exact Set.disjoint_left.1 (hf f hm) mem h
  row x := (fp x).toLocal

def eligible (fs : History Digest.Place) (p : Digest.Place) (i : Fin 4) :=
  ∀ j, PhysSelect.stratum fs p = some j → i.val ≤ j

variable {O Out : Type} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
  {S : Salt → BitVec 256 → Stages O Out}

structure Fields (s : MachineState) (S : Salt → BitVec 256 → Stages O Out)
    (n : ℕ) (fs : History Digest.Place) (L : Set D) (x : RetryPrefix.Env D (2^25))
    (a : BitVec 256) (p : Digest.Place) where
  bad : Fin 4 → (D → Ans) → Prop
  inside : ∀ i, eligible fs p i → Inside L x.1 i (bad i)
  stops : ∀ w st,
    (S (Loop.nonce (Loop.baseOf s (extend D ∅ (Refresh.paint L x.1 w))) (2^25) n) a).outcome
      (frameTape s n L x a w) p = Sum.inl st →
    eligible fs p ⟨idx st, by cases st <;> decide⟩ →
    bad ⟨idx st, by cases st <;> decide⟩ (Refresh.paint L x.1 w)

theorem rate {lost : OracleComp HashSpec Bool} {m : Message}
    (R : RunReach (D := D) s visit) (G : Avg2.GateCore s mark visit lost R.base)
    (loaded : Loop.Loaded s m) (rf : DirectReplay.Flags visit S)
    (rows : ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
      ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
        (n+1) (k+1) fs x →
      ∀ a p, Digest.select mark fs a = some p → ¬ Digest.used fs p →
          Nonempty (Fields s S n fs (lockedRun s R.base R.foot fs) x a p)) :
    Avg2.FreshVisitAvg s mark visit lost R.base R.foot FreshRetry.ceiling := by
  apply DirectAverage.fresh
  intro n k fs x hr a p hit free
  obtain ⟨r⟩ := rows n k fs x hr a p hit free
  let L := lockedRun s R.base R.foot fs
  let event := fun (i : Fin 4) (w : D → Ans) =>
    eligible fs p i ∧ r.bad i (Refresh.paint L x.1 w)
  refine ⟨⟨event,?_,?_⟩⟩
  · intro w h
    obtain ⟨q,st,hq,ev⟩ := DirectReplay.stopped s mark visit h
    have eq := Option.some.inj (hq.symm.trans hit)
    subst q
    rw [rf.compose, Stages.compose_eval] at ev
    have active : eligible fs p ⟨idx st,by cases st <;> decide⟩ :=
      fun _ hj => DirectReplay.replayed R G loaded rf hr hit free hj _ w ev
    have mem : event ⟨idx st,by cases st <;> decide⟩ w :=
      ⟨active,r.stops w st ev active⟩
    cases st
    · exact .inl mem
    · exact .inr (.inl mem)
    · exact .inr (.inr (.inl mem))
    · exact .inr (.inr (.inr mem))
  · intro i
    by_cases ok : eligible fs p i
    · refine (pr_mono ?_).trans (r.inside i ok).bound
      exact fun _ h => h.2
    have none (w : D → Ans) : ¬ event i w := fun h => ok h.1
    have pos : (0 : ℝ) ≤ (share i.val : ℝ) := by
      apply Rat.cast_nonneg.mpr
      unfold share
      positivity
    simpa [pr,none] using pos

end
end Uniform2752.GiveUp.DirectRows
