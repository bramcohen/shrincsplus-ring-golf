import SignDirectRows2752

namespace Uniform2752.GiveUp.LogRows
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


open Phys (ReadyPhys selectPhys selectPhys_some jobPhys footPhys frame_retry ReplayFacts
  shared_fails_low)
open DirectRows (Fields eligible)
open Uniform2752.FreshRetry (ceiling)

variable {O Out : Type} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
  {S : Salt → BitVec 256 → Stages O Out} {C : Set D} {R : ℕ → Digest.Place → Set D}

theorem acceptance (mark : Digest.Mark) (fs : History Digest.Place) :
    pr (fun a => ∃ p, selectPhys mark fs a = some p) ≤ ((1320465/10^11 : ℚ) : ℝ) := by
  refine le_trans ?_ (Rat.cast_le.mpr Digest.caps.1)
  rw [← Digest.accepted mark]
  apply pr_mono
  rintro a ⟨p,h⟩
  exact ⟨p,(selectPhys_some h).1,trivial⟩

def Rate (s : MachineState) (mark : Digest.Mark)
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
    (lost : OracleComp HashSpec Bool) (C : Set D) (R : ℕ → Digest.Place → Set D) : Prop :=
  ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyPhys s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    (𝔼 o, retried (Refresh.frame (jobPhys mark visit) s n fs
      (lockedRun s C (footPhys C R) fs) x o)) ≤ ceiling 0

theorem rate {lost : OracleComp HashSpec Bool}
    (rf : ReplayFacts s visit S C R)
    (rows : ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
      ReadyPhys s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
        (n+1) (k+1) fs x →
      ∀ a p, selectPhys mark fs a = some p →
          Nonempty (Fields s S n fs (lockedRun s C (footPhys C R) fs) x a p)) :
    Rate s mark visit lost C R := by
  intro n k fs x hr
  let frame := fun o : BitVec 256 × (D → Ans) =>
    Refresh.frame (jobPhys mark visit) s n fs (lockedRun s C (footPhys C R) fs) x o
  refine DirectAverage.frame_le (selectPhys mark fs) (fun _ => False)
    (acceptance mark fs) (by simp [pr]) frame ?_ ?_
  · intro a w h
    obtain ⟨p,_,hit,_⟩ := frame_retry s mark visit h
    exact ⟨p,hit⟩
  intro a p hit _
  obtain ⟨r⟩ := rows n k fs x hr a p hit
  let L := lockedRun s C (footPhys C R) fs
  let event := fun (i : Fin 4) (w : D → Ans) =>
    eligible fs p i ∧ r.bad i (Refresh.paint L x.1 w)
  refine Four.le ⟨event,?_,?_⟩
  · intro w h
    obtain ⟨q,st,hq,ev⟩ := frame_retry s mark visit h
    have eq := Option.some.inj (hq.symm.trans hit)
    subst q
    rw [rf.compose, Stages.compose_eval] at ev
    have active : eligible fs p ⟨idx st,by cases st <;> decide⟩ :=
      fun _ hj => shared_fails_low rf hr hit hj _ w ev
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
end Uniform2752.GiveUp.LogRows
