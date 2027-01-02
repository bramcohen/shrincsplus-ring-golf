import SignOwnerPrefixCaller
import SignOwnerScanOutput
import SignOwnerOfferLoop

/-! Retain the live visit together with the winning pair when the
right full handler runs both children and the owner scan. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

variable {s t u : MachineState} {h : Tree} {i b n : Nat} {q : Hash}
  {l g : HT3.Loop.Layout}

theorem Saved.retains (keep : Saved s t) : Retains s t := by
  intro x hx
  apply keep
  omega

theorem Saved.visit (keep : Saved s t) : Attached.Route.Frame VisitData.region s t := by
  intro x hx
  apply keep
  rcases hx with (small|high)|bitmap|((heap|cell)|payload)|counter|fields
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact .inl (by decide)
  · omega
  · unfold Bitmap.Region at bitmap; omega
  · unfold SavedPath.region at heap; omega
  · have := cell.bounds; omega
  · unfold Menu.payloadWords at payload; omega
  · simp only [Attached.Route.Counter,List.mem_cons,List.not_mem_nil,or_false] at counter
    rcases counter with rfl|rfl|rfl|rfl|rfl <;> exact .inl (by decide)
  · rcases fields with low|low|rfl
    · omega
    · omega
    · exact .inl (by decide)

/-- Children consume HASH blocks but leave the full offer credit for
the root. The split separates completion of the left prefix from the
last full handler, including the already-populated part of its list. -/
structure Reached (h : Tree) (q : Hash) (l : HT3.Loop.Layout)
    (s t : MachineState) (b : Nat) : Prop where
  run : Run q s t b
  split : ∃ u before final, Run q s u before ∧ Run q u t final ∧
    before ≤ 2*9667-l.r ∧ final ≤ 9667 ∧ b = before+final
  bound : l.r + b ≤ 3*9667
  ready : Ready h t
  ctrl : Control h t
  credit : count t = count s
  saved : Saved s t

theorem Both.reached (a : Both h l g i s) (control : Control h s) (hash : Hash) :
    ∃ t b, Reached h hash l s t b := by
  obtain ⟨u,b,d,r,pre,bound,cap,last,ctl,credit,memory⟩ := a.to_last control hash
  obtain ⟨t,_,n,_,post,out,_,ready⟩ := Batch.ready last hash
  obtain ⟨ctrl,budget⟩ := last.control out ctl
  have limit := out.count.trans_eq cap
  have := a.fits
  have := a.capacity
  refine ⟨t,b+n,pre.trans post,⟨u,b,n,pre,post,bound,limit,rfl⟩,by omega,
    ready,ctrl,budget.trans credit,?_⟩
  have := last.high
  intro x hx
  exact (last.memory out x (by omega)).trans (memory x hx)

/-- A caller needs x2 and the live visit data on a miss, in addition
to the credit, frame and selected candidate retained by Pass. -/
structure Returned (h : Tree) (q : Hash) (s t : MachineState) (b : Nat) : Prop
    extends Pass h q s t b where
  base : t.getReg .x2 = s.getReg .x2
  visit : Attached.Route.Frame VisitData.region s t

private theorem transfer (out : Progress h q s t b) (ctl : Control h s) :
    t.getReg .x2 = s.getReg .x2 ∧ Attached.Route.Frame VisitData.region s t := by
  cases out with
  | miss _ _ keep _ _ _ base mem =>
    exact ⟨base.trans (keep.regs _ (by decide)),fun x _ => congrFun (mem.trans keep.mem) x⟩
  | paid _ _ keep _ _ _ done =>
    exact ⟨done.base.trans ctl.state.symm,
      fun x hx => (done.route_frame x hx).trans (congrFun keep.mem x)⟩

private theorem selected (out : Progress h q s t b) (ctl : Control h s)
    (yes : Callback.Back h t 1) : ∃ u k, b = k+1 ∧ Winner h q s u t k := by
  cases out with
  | miss _ _ _ _ _ back _ _ => exact absurd (yes.2.symm.trans back.2) (by decide)
  | paid u pre kept site more offer done =>
    have same : count u = count s := by
      unfold count MachineState.getWord32 MachineState.getMem
      rw [kept.mem]
    exact ⟨u,0,rfl,pre,fun x _ _ => congrFun kept.mem x,by rw [same,Nat.add_zero],
      site,ctl.move kept,more,offer,done,yes⟩

/-- Retain the retry frame along the very sequence used to determine
the winning callback. Each resumption spends one offer credit. -/
theorem scan {s : MachineState} (start : Ready h s) (ctl : Control h s) (hash : Hash) :
    ∃ t b, Returned h hash s t b := by
  obtain ⟨u,b,run,out⟩ := progress start ctl hash
  have debit := out.debit
  obtain ⟨base,frame⟩ := transfer out ctl
  rcases out.next ctl with miss|stop|hit|⟨paid,_,control,next⟩
  · exact ⟨u,b,⟨run,debit,out.frame,.inl miss⟩,base,frame⟩
  · exact ⟨u,b,⟨run,debit,out.frame,.inr (.inl stop)⟩,base,frame⟩
  · exact ⟨u,b,⟨run,debit,out.frame,.inr (.inr (selected out ctl hit))⟩,base,frame⟩
  obtain ⟨t,n,tail⟩ := scan next control hash
  exact ⟨t,b+n,tail.toPass.prepend run out.frame debit,tail.base.trans base,
    fun x hx => (tail.visit x hx).trans (frame x hx)⟩
termination_by (count s).toNat
decreasing_by omega

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
