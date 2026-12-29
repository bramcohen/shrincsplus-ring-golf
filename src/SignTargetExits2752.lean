import SignTargetReplay2752

/-! Turn normalized machine exits into the first failing stage.
See docs/reduction/SignTargetStages2752.md. -/
namespace Alias29.U2752.Signer.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Machine.Base (ExecCost)
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.KeygenPath (selfRunUntil queryTrace)
open Uniform2752.SignRows (AddressStages Stages Record)
open Uniform2752.Digest (Place)
open Uniform2754.Calls.Digest (Stage)
open Attached (Layer missPC)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
attribute [local irreducible] run

abbrev Segment := OracleComp HashSpec (MachineState × ExecCost)

structure Advance (h : Hash) (l : Layer) (base selected : Segment) (t : ℕ) : Prop where
  hit : (evalWithAnswerFn h base).1.pc = successPC l
  subset : ∀ q ∈ queryTrace h selected, q ∈ queryTrace h base
  target : readTarget (evalWithAnswerFn h selected).1 = t

def Miss (h : Hash) (l : Layer) (base : Segment) : Prop :=
  (evalWithAnswerFn h base).1.pc = missPC l

variable {L : Type} {h : Hash} {l : Layer} {t : ℕ}

theorem Advance.result (f : L → Segment) (b i : L) (ok : Advance h l (f b) (f i) t) :
    (evalWithAnswerFn h (AddressStages.selectLeaf (fromLeaf f b l) i)).2 = (true,t) := by
  rw [leaf_eval f b i l h (ImageStages.trace_within _ _ _ ok.subset)]
  simp [ok.hit, ok.target]

theorem Miss.result (f : L → Segment) (b i : L) (ok : Miss h l (f b)) :
    (evalWithAnswerFn h (AddressStages.selectLeaf (fromLeaf f b l) i)).2.1 = false := by
  have ne : missPC l ≠ successPC l := by cases l <;> decide
  unfold Miss at ok
  simp only [AddressStages.select_eval, fromLeaf, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    Record.value, ok, decide_eq_false ne]

variable {v : MachineState} {r : Salt} {a : BitVec 256} {p : Place} {u w : ℕ}

def Top (v : MachineState) (h : Hash) (p : Place) (t : ℕ) : Prop :=
  Advance h .ht2 (run v .ht2 0 (0,0,0,p.2.2.2)) (run v .ht2 0 (0,0,p.2.2)) t

def Middle (v : MachineState) (h : Hash) (p : Place) (t u : ℕ) : Prop :=
  Advance h .ht1 (run v .ht1 t (0,0,p.2.2)) (run v .ht1 t (0,p.2)) u

def Bottom (v : MachineState) (h : Hash) (p : Place) (u w : ℕ) : Prop :=
  Advance h .ht0 (run v .ht0 u (0,p.2)) (run v .ht0 u p) w

theorem Top.result (pass : Top v h p t) :
    ((S v r a).r3 h p).2 = (true,t) :=
  Advance.result (fun c => run v .ht2 0 (0,0,c,p.2.2.2)) 0 p.2.2.1 pass

theorem Middle.result (top : Top v h p t) (pass : Middle v h p t u) :
    ((S v r a).r2 h p).2 = (true,u) := by
  rw [Stages.r2, top.result]
  exact Advance.result (fun b => run v .ht1 t (0,b,p.2.2)) 0 p.2.1 pass

theorem Bottom.result (top : Top v h p t) (mid : Middle v h p t u) (pass : Bottom v h p u w) :
    ((S v r a).r1 h p).2 = (true,w) := by
  rw [Stages.r1, mid.result top]
  exact Advance.result (fun i => run v .ht0 u (i,p.2)) 0 p.1 pass

theorem miss3 (fail : Miss h .ht2 (run v .ht2 0 (0,0,0,p.2.2.2))) :
    AddressStages.Stops (S v r a) h p .third :=
  Miss.result (fun c => run v .ht2 0 (0,0,c,p.2.2.2)) 0 p.2.2.1 fail

theorem miss2 (top : Top v h p t) (fail : Miss h .ht1 (run v .ht1 t (0,0,p.2.2))) :
    AddressStages.Stops (S v r a) h p .second := by
  constructor
  · rw [top.result]
  · rw [Stages.r2, top.result]
    exact Miss.result (fun b => run v .ht1 t (0,b,p.2.2)) 0 p.2.1 fail

theorem miss1 (top : Top v h p t) (mid : Middle v h p t u)
    (fail : Miss h .ht0 (run v .ht0 u (0,p.2))) :
    AddressStages.Stops (S v r a) h p .first := by
  refine ⟨?_,?_,?_⟩
  · rw [top.result]
  · rw [mid.result top]
  · rw [Stages.r1, mid.result top]
    exact Miss.result (fun i => run v .ht0 u (i,p.2)) 0 p.1 fail

def finalState (v : MachineState) (h : Hash) (r : Salt) (a : BitVec 256) (p : Place) (w : ℕ) :=
  (evalWithAnswerFn h (selfRunUntil image (fun s => s.pc = 0x1450 ∨ s.pc = 0x136c)
    CYCLE_LIMIT (ownerStart v r a p w))).1

theorem owner_result (top : Top v h p t) (mid : Middle v h p t u) (bot : Bottom v h p u w) :
    ((S v r a).r0 h p).2 =
      if ImageStages.issued (finalState v h r a p w) then some () else none := by
  rw [Stages.r0, bot.result top mid]
  change (evalWithAnswerFn h (owner v r a p w)).2 = _
  simp only [owner, evalWithAnswerFn_bind, evalWithAnswerFn_pure, finalState]

theorem miss0 (top : Top v h p t) (mid : Middle v h p t u) (bot : Bottom v h p u w)
    (fail : ImageStages.issued (finalState v h r a p w) = false) :
    AddressStages.Stops (S v r a) h p .owner := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [top.result]
  · rw [mid.result top]
  · rw [bot.result top mid]
  · rw [owner_result top mid bot, fail]
    rfl

theorem issue (top : Top v h p t) (mid : Middle v h p t u) (bot : Bottom v h p u w)
    (ok : ImageStages.issued (finalState v h r a p w) = true) :
    (S v r a).outcome h p = Sum.inr () := by
  unfold Stages.outcome
  rw [top.result, mid.result top, bot.result top mid, owner_result top mid bot, ok]
  rfl

end
end Alias29.U2752.Signer.Scan.TargetStages
