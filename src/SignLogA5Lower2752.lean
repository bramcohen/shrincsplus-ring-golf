import SignLogA5History2752
import SignLogA5Packets2752
import SignLogA5Permit2752
import SignPathGaps
import SignLogCompareReport2752

/-! See docs/reduction/SignLogA5Lower2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.U2752.Signer.Scan
open Attached (Inputs lower Handoff Layer resultPC pathPC revealSteps advanceCost markBase count)
open Attached.Route (Request Report Following row cursor)
open TargetStages (stop successPC)
open TargetStages.Issue (Prefix TreePath ownerStop)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {s t u v old decoded : MachineState} {h : Hash} {l : Layer} {p : Place}
    {r k n b : ℕ} {pairs : Lower.Pairs}

theorem suffixCounted_native (h : Hash) (a : Inputs l r k pairs s)
    (path : Lower.Output (lower l) r k pairs s t) (mid : HT3.PathFrame s t) :
    ∃ v c, Prefix image h (nextStop l) t v (revealSteps l + advanceCost l) ∧
      Steps image t (revealSteps l + advanceCost l) c v ∧
      Handoff l r k pairs s v ∧ LowerFrame s t ∧ LowerFrame t v ∧ PathWire.Span t v ∧
      (LogCap.HasCounts v → LogCap.HasCounts t) := by
  obtain ⟨u,copy,here,x2,frame,marks⟩ := a.reveal path
  obtain ⟨v,call,jump,base,pad⟩ := Attached.advance here x2
  have out := Attached.assemble a path frame marks jump base pad
  have fr : LowerFrame t v := by
    apply LowerFrame.of_full
    intro x hx
    obtain ⟨ne,bound⟩ := away hx
    have lim := Attached.mark_bounds l
    exact (pad x ne).trans (frame x (by omega))
  have pads : PathWire.SamePads s v := by
    apply (PathWire.same_of_frame mid).trans
    apply PathWire.same_of_range
    intro x lo _
    have := Attached.mark_bounds l
    exact (pad x (by rintro rfl; exact absurd lo (by decide))).trans (frame x (by omega))
  have prev : LowerFrame s t :=
    (LowerFrame.handoff out pads).trans
      (LowerFrame.of_full (fun x hx => (fr.full x hx).symm))
  have safe : ∀ z : MachineState, Direct.inside interior z.pc → ¬ nextStop l z := by
    intro z hz
    cases l with
    | ht2 => exact avoid hz .ht1
    | ht1 => exact avoid hz .ht0
    | ht0 => exact avoid_owner hz
  have go : ¬ nextStop l t := by
    cases l <;> simp only [nextStop,stop,ownerStop,path.pc] <;> decide
  have first : Direct.inside revealWindows t.pc := by rw [path.pc]; cases l <;> decide
  have run := copy.trans call
  refine ⟨v,_,reveal_prefix safe first go run,Direct.transport reveal_valid first run,out,prev,fr,?_,?_⟩

  · intro x lo hi
    have := Attached.mark_bounds l
    exact (pad x (by rintro rfl; exact absurd lo (by decide))).trans (frame x (by omega))
  · intro tab
    apply allCounts.preserve tab
    intro x hx
    have lim := hx.bounds
    have := Attached.mark_bounds l
    exact ((pad x (by rintro rfl; exact absurd lim (by decide))).trans (frame x (by omega))).symm

theorem suffixCounted (h : Hash) (a : Inputs l r k pairs s)
    (path : Lower.Output (lower l) r k pairs s t) (mid : HT3.PathFrame s t) :
    ∃ v, Prefix image h (nextStop l) t v (revealSteps l + advanceCost l) ∧
      Handoff l r k pairs s v ∧ LowerFrame s t ∧ LowerFrame t v ∧ PathWire.Span t v ∧
      (LogCap.HasCounts v → LogCap.HasCounts t) := by
  obtain ⟨v,_,path,_,out,prev,fr,span,count⟩ := suffixCounted_native h a path mid
  exact ⟨v,path,out,prev,fr,span,count⟩

end Alias29.U2752.SignerLog.Scan.PathWindow

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Attached (Layer lower revealSteps advanceCost)
open Attached.Route (Request Report Following HeadFrame Picked row_eq cursor_eq)
open Alias29.U2752.LogCap (HasCounts)
open Alias29.U2752.LogHeap.Logical.Traverse (judgeIndex heapAllowed)
open Issue (Prefix TracePrefix treeRun)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {x : Paid} {d w u s : MachineState} {l : Layer} {y : ℕ}

def highFrame (s t : MachineState) : Prop :=
  ∀ q : Word, 0x800000 ≤ q.toNat → t.getMem q = s.getMem q

theorem highFrame.top {t : MachineState} (f : highFrame s t) (b : TopBank s) :
    TopBank t :=
  b.move (.of_frame fun q hq => f q ((by decide : 0x800000 ≤ 0x830000).trans hq.1))

theorem highFrame.next {t : MachineState} (f : highFrame s t) (b : nextBank l s) :
    nextBank l t :=
  BankFrame.lower (fun q lo _ => f q lo) b

private theorem protectedHigh {k : ℕ} (room : k ≤ 32) (q : Word) (hq : 0x800000 ≤ q.toNat) :
    Lower.Protected (lower l) k q := by
  have := Lower.dst_nat room
  refine ⟨.inr (by omega),?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro (e|e|e|e|e) <;> rw [e] at hq <;> cases l <;> exact absurd hq (by decide)

private theorem handHigh {r k : ℕ} {pairs : Lower.Pairs} {t : MachineState}
    (a : Attached.Inputs l r k pairs s) (hand : Attached.Handoff l r k pairs s t) :
    highFrame s t := by
  intro q hq
  have := Attached.mark_bounds l
  exact hand.frame q ⟨protectedHigh (l := l) (Nat.le_trans (Nat.le_add_right _ _) a.room) q hq,
    by rintro rfl; exact absurd hq (by decide),.inr (by omega)⟩

theorem banksOfStep {t : MachineState} (a : handedStep x d l s y u t) :
    BankFrom x.old t ∧ nextBank l t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,b,c⟩ := a
  exact ⟨b,c⟩

structure Entry (x : Paid) (d w : MachineState) (l : Layer) (y : ℕ)
    (u s : MachineState) : Prop where
  top : BankFrom x.old s
  current : incomingBank l s
  prior : priorTo x d w l s
  req : Request retryExtra x.old d x.p x.n x.k l s
  counts : HasCounts s
  pre : ∃ j, Prefix image x.h (stop l) u s j ∧ j + reportSteps l ≤ allowance l
  frame : LowerFrame u s
  target : (l = .ht2 ∧ y = 0) ∨ readTarget s = y

def ProductAt (x : Paid) (l : Layer) (y : ℕ) (s : MachineState)
    (P : MachineState → List Query → Prop := fun _ _ => True) : Prop :=
  finished x.h (stop l) (addr (judgeIndex l) x.p) (start x.v (baseAt x.p l) y l) ∧
  ∃ t i qs, Prefix image x.h (stop l) s t i ∧
    TracePrefix x.h (stop l) s t i qs ∧ heapAllowed x.p l qs ∧
    i + (684 * Attached.Route.depth x.p l + 682) ≤ reportSteps l ∧
    Report retryExtra x.p l s t ∧ HasCounts t ∧ BankFrom x.old t ∧
    MatchReport x.h x.v t l y x.p (baseAt x.p l) (chosenAt x.p l) ∧ P t qs ∧
    (t.getReg .x10 = 1 → nextBank l t ∧ PathWire.Span s t ∧ (HeadFrame s t ∧ Attached.Route.LowerCall.Preserved s t) ∧
      ∃ pairs, Picked x.p l pairs t ∧ (sourceBounds x.p l t pairs ∧ SelectedUpper x.h l t ∧ ArchiveAt x.h x.p l s t) ∧
        PathWire.LowerSiblings x.p (lower l) pairs t)

theorem entryOfIncoming (launch : Launch x d w) (inc : incoming x d w l y u) :
    ∃ s, Entry x d w l y u s := by
  cases l with
  | ht2 =>
    change y = 0 ∧ u = w at inc
    obtain ⟨hy,hu⟩ := inc
    subst y u
    exact ⟨w,⟨launch.bank,((BankFrame.attached launch.hit).trans (.of_path launch.frame)).kept⟩,launch.bank,rfl,launch.request,launch.counts,⟨0,Prefix.refl,by decide⟩,
      ⟨fun _ _ => rfl,fun _ _ => rfl⟩,.inl ⟨rfl,rfl⟩⟩
  | ht1 =>
    obtain ⟨v,z,prev,step⟩ := inc
    change v = w at prev
    subst v
    exact ⟨z,(banksOfStep step).1,(banksOfStep step).2,⟨y,u,step⟩,step.2.2.2.2.1,step.2.2.2.2.2.2.1,
      ⟨567,step.2.2.1,by decide⟩,step.2.2.2.1,.inr step.2.2.2.2.2.1⟩
  | ht0 =>
    obtain ⟨v,z,prev,step⟩ := inc
    obtain ⟨y',u',two⟩ := prev
    exact ⟨z,(banksOfStep step).1,(banksOfStep step).2,⟨y',u',v,y,u,two,step⟩,step.2.2.2.2.1,step.2.2.2.2.2.2.1,
      ⟨346,step.2.2.1,by decide⟩,step.2.2.2.1,.inr step.2.2.2.2.2.1⟩

/-- The actual report tape ends at the same framed handoff as `nextReady`. -/
def MatchedHandoff (x : Paid) (d w : MachineState) (l : Layer) (y : ℕ) (s : MachineState)
    (P : MachineState → List Query → Prop := fun _ _ => True) : Prop :=
  ∃ (report reveal following : MachineState) (qs : List Query) (i n c : ℕ),
    Prefix image x.h (stop l) s report i ∧ TracePrefix x.h (stop l) s report i qs ∧
    heapAllowed x.p l qs ∧ P report qs ∧ Steps image report n c following ∧
    Prefix image x.h (PathWindow.nextStop l) reveal following (revealSteps l + advanceCost l) ∧
    nextReady x d w l (readTarget (evalWithAnswerFn x.h (run x.v l y (chosenAt x.p l))).1) reveal ∧
    Following retryExtra x.old d x.p x.n x.k l following ∧ HasCounts following

theorem lowerBodyFromReport_with_handoff {P : MachineState → List Query → Prop}
    (a : Entry x d w l y u s) (r : ProductAt x l y s P) :
    finished x.h (stop l) (addr (judgeIndex l) x.p) (start x.v (baseAt x.p l) y l) ∧
    Compare x.h x.v u l y (baseAt x.p l) (chosenAt x.p l)
      (nextReady x d w l) (allowance l) ∧ HasCounts (treeRun x.h u l).1 ∧
      BankFrom x.old (treeRun x.h u l).1 ∧
      ((evalWithAnswerFn x.h (run x.v l y (baseAt x.p l))).1.pc = successPC l →
        MatchedHandoff x d w l y s P) := by
  obtain ⟨base,t,i,qs,runP,reads,allowed,budget,rep,tab,top,matchR,reportData,keep⟩ := r
  obtain ⟨k,pre,room⟩ := a.pre
  have path := pre.trans runP
  have small : allowance l ≤ CYCLE_LIMIT := by cases l <;> decide
  refine ⟨base,?_⟩
  by_cases yes : (evalWithAnswerFn x.h (run x.v l y (baseAt x.p l))).1.pc = successPC l
  · obtain ⟨one,sub,eq⟩ := matchR.1 yes
    obtain ⟨bank,span,⟨head,kept⟩,pairs,pick,⟨bounds,call,archive⟩,slots⟩ := keep one
    have prev := a.req.toSaved.move rep.frame rep.base
    have input := pick.inputs prev ((rep.selected one).1.trans a.req.cursor)
    obtain ⟨v,j,_,tree,native,price,out,mid⟩ := PathWindow.cut_framed_native x.h input rep.back one
    obtain ⟨z,_,post,suffix,hand,fr,last,reveal,back⟩ := PathWindow.suffixCounted_native x.h input out mid
    have next := PathWindow.following prev hand (fr.trans last)
    have same := eq v j tree price
    have carry : readTarget z = readTarget v := by
      unfold readTarget
      rw [hand.target,out.target]
    have tabZ := LogCap.carry_handoff hand tab
    have tabV := back tabZ
    have len : j ≤ 684 * Attached.Route.depth x.p l + 682 := price
    have cost : k+i+j ≤ allowance l := by omega
    have full : Issue.TreePath x.h l u v (k+i+j) := ⟨path.trans tree.path,tree.pc⟩
    have frame := a.frame.trans ((LowerFrame.of_full rep.frame).trans fr)
    have high := handHigh input hand
    have treeHigh : highFrame t v :=
      fun q hq => out.frame q (protectedHigh (l := l) (Nat.le_trans (Nat.le_add_right _ _) input.room) q hq)
    rw [row_eq,cursor_eq] at out
    let stage : PathWire.Stage x.p (lower l) s z :=
      ⟨t,v,pairs,prev.table,span,out,mid,reveal⟩
    have ready : nextReady x d w l
        (readTarget (evalWithAnswerFn x.h (run x.v l y (chosenAt x.p l))).1) v :=
      ⟨s,z,a.prior,same,tabV,post,last,next,carry.trans same,tabZ,stage,
        ⟨rfl,⟨a.req,kept,call,top,archive⟩,pick⟩,⟨head,hand⟩,bounds,slots,
        top.extend (fun q lo _ => high q lo),high.next bank⟩
    refine ⟨compare_of_paths (fun _ => ?_) (fun no => (no yes).elim) small,?_,?_,?_⟩
    · exact ⟨sub,v,k+i+j,full,cost,ready,frame⟩
    · rw [(full.result (cost.trans small)).1]
      exact tabV
    · rw [(full.result (cost.trans small)).1]
      exact top.extend (fun q lo _ => treeHigh q lo)
    · intro _
      exact ⟨t,v,z,qs,i,_,_,runP,reads,allowed,reportData,native.trans suffix,post,ready,next,tabZ⟩
  · have zero := matchR.2 yes
    have cost : k+i+4 ≤ allowance l := by omega
    obtain ⟨v,pv,fail⟩ := report_miss path a.frame rep zero cost
    have pc : t.pc = (lowerRow l).caller := rep.back.trans (by cases l <;> rfl)
    obtain ⟨z,post,last,_,mem⟩ := (lowerRow l).stopped_zero x.h t pc zero
    rw [show (lowerRow l).test = stop l by cases l <;> rfl] at post
    have stopZ : z.pc = missPC l := last.trans (by cases l <;> rfl)
    have endZ := (path.trans post).finish (Or.inl (Or.inr (Or.inl stopZ))) (cost.trans small)
    have state : (treeRun x.h u l).1 = z := congrArg Prod.fst endZ
    refine ⟨compare_of_paths (fun hit => (yes hit).elim)
      (fun _ => ⟨v,k+i+4,pv,fail⟩) small,?_,?_,fun hit => (yes hit).elim⟩
    · rw [state]
      exact allCounts.preserve tab (fun q _ => mem q)
    · rw [state]
      have high : highFrame t z := fun q _ => mem q
      exact top.extend (fun q lo _ => high q lo)

theorem lowerBodyFromReport (a : Entry x d w l y u s) (r : ProductAt x l y s) :
    finished x.h (stop l) (addr (judgeIndex l) x.p) (start x.v (baseAt x.p l) y l) ∧
    Compare x.h x.v u l y (baseAt x.p l) (chosenAt x.p l)
      (nextReady x d w l) (allowance l) ∧ HasCounts (treeRun x.h u l).1 ∧
      BankFrom x.old (treeRun x.h u l).1 := by
  obtain ⟨base,compare,count,bank,_⟩ := lowerBodyFromReport_with_handoff a r
  exact ⟨base,compare,count,bank⟩

#print axioms PathWindow.suffixCounted
#print axioms highFrame.top
#print axioms highFrame.next
#print axioms banksOfStep
#print axioms entryOfIncoming
#print axioms ProductAt
#print axioms lowerBodyFromReport
#print axioms lowerBodyFromReport_with_handoff
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
