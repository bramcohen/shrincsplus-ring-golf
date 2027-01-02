import SignOwnerPrefixVisit

/-! One run from the right full handler. Count the two children
separately from the offers and follow each return into the caller. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open RingRows (Run)
open PathWire (Header)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {start root s t u : MachineState} {h : Tree} {q : Hash} {p : Place}
  {l g : HT3.Loop.Layout} {i n b k : Nat}

/-- Only offers debit the live counter. Both child stages and the
scan preserve the caller's path data and the pending visit. -/
structure Passage (h : Tree) (q : Hash) (l : HT3.Loop.Layout)
    (start root t : MachineState) (n b : Nat) : Prop where
  children : Reached h q l start root n
  result : Returned h q root t b
  run : Run q start t (n+b)
  debit : (count t).toNat + b = (count start).toNat
  bound : n + b ≤ 3*9667-l.r + (count start).toNat
  base : t.getReg .x2 = start.getReg .x2
  keep : Retains start t
  visit : Attached.Route.Frame VisitData.region start t

theorem Both.pass (a : Both h l g i start) (control : Control h start) (hash : Hash) :
    ∃ root t n b, Passage h hash l start root t n b := by
  obtain ⟨root,n,pre⟩ := a.reached control hash
  obtain ⟨t,b,out⟩ := scan pre.ready pre.ctrl hash
  have debit := out.debit.trans (congrArg BitVec.toNat pre.credit)
  have limit := pre.bound
  exact ⟨root,t,n,b,pre,out,pre.run.trans out.run,debit,by omega,
    out.base.trans (pre.ctrl.state.trans control.state.symm),
    pre.saved.retains.trans out.kept.retains,
    fun x hx => (out.visit x hx).trans (pre.saved.visit x hx)⟩

/-- The jump to the owner retry site preserves the remaining count,
path buffer and pending visit, including x2. -/
def Retry (h : Tree) (q : Hash) (start t : MachineState) (fee : Nat) :=
  Callback.Back h t 0 ∧ ∃ v, Steps image t 4 4 v ∧ Run q start v fee ∧
    v.pc = 0x1450 ∧ v.getReg .x2 = start.getReg .x2 ∧
    (∀ x, v.getMem x = t.getMem x) ∧ count v = count t ∧
    Retains start v ∧ Attached.Route.Frame VisitData.region start v

/-- The stop tag takes the three-instruction reject test and the
three-cycle failure exit. Neither consumes an additional block. -/
def Rejected (h : Tree) (q : Hash) (start t : MachineState) (fee : Nat) :=
  Callback.Back h t 4 ∧ ∃ v, Steps image t 3 3 v ∧ v.pc = 0x136c ∧
    (∀ (hash : Hash) fuel, evalWithAnswerFn hash (Riscv.execute image (fuel+6) t) =
      ⟨.failure,Scan.halt v,6,0⟩) ∧
    ∃ d c, ∀ fuel, evalWithAnswerFn q (Riscv.execute image (fuel+6+d) start) =
      ⟨.failure,Scan.halt v,c+6,fee⟩

/-- The candidate, prefix credit and answer all come from this
execution. Input records refer to the entry before the right child.
The remaining link and value conditions can be read at the winner
or from the completed child lists with the two winning pointers. -/
def Selected (p : Place) (run : Passage h q l start root t n b) :=
  ∃ u k, b = k+1 ∧ (count u).toNat = (count t).toNat+1 ∧ Run q start u (n+k) ∧
    ∃ win : Winner h q root u t k, query u = query (withPair root u) ∧
    ∀ {a : BitVec 256} {old d : MachineState},
      Header start → ∀ f : Attached.Route.Records p a old d start,
        let pre := run.children.saved.retains
        Outputs ((pre.trans win.kept.retains).records f) q start t (n+b) ∧
        Outputs ((pre.trans (Retains.withPair root u)).records f) q start t (n+b)

theorem Passage.retry (run : Passage h q l start root t n b)
    (caller : h.link = (Attached.Route.height p).link) (back : Callback.Back h t 0) :
    Retry h q start t (n+b) := by
  obtain ⟨v,jump,pc,base,mem⟩ := Owner.link_retry (back.1.trans caller) back.2
  refine ⟨back,v,jump,run.run.trans (.steps jump),pc,base.trans run.base,mem,?_,
    fun x hx => (mem x).trans (run.keep x hx),fun x hx => (mem x).trans (run.visit x hx)⟩
  unfold count MachineState.getWord32
  rw [mem]

theorem Passage.reject (run : Passage h q l start root t n b)
    (caller : h.link = (Attached.Route.height p).link) (back : Callback.Back h t 4) :
    Rejected h q start t (n+b) := by
  obtain ⟨v,jump,pc,_,_⟩ := Owner.link_reject (back.1.trans caller) back.2
  have stop (hash : Hash) (fuel : Nat) :
      evalWithAnswerFn hash (Riscv.execute image (fuel+6) t) = ⟨.failure,Scan.halt v,6,0⟩ := by
    rw [show fuel+6 = fuel+3+3 from rfl,jump.execute,evalWithAnswerFn_map,Scan.failure pc]
    rfl
  obtain ⟨d,c,path⟩ := run.run.execute
  refine ⟨back,v,jump,pc,stop,d,c,fun fuel => ?_⟩
  rw [path,stop]
  rfl

theorem Passage.selected (run : Passage h q l start root t n b)
    (caller : h.link = (Attached.Route.height p).link) (win : Winner h q root u t k)
    (paid : b = k+1) : Selected p run := by
  have bought := run.result.debit
  have remaining := win.debit
  refine ⟨u,k,paid,by omega,run.children.run.trans win.pre,win,win.reads.query_eq,?_⟩
  intro a old d header f
  have actual := win.outputs caller run.children.run run.children.saved.retains f header
  have earlier := win.reads.outputs ((run.children.saved.retains.trans
    (Retains.withPair root u)).records f) actual
  rw [← paid] at actual earlier
  exact ⟨actual,earlier⟩

/-- The input contains no intermediate state, choice of pair, offer
count or terminal verdict. Only the successful branch needs records
and a header to identify the packed signature. -/
theorem Both.to_output (a : Both h l g i start) (control : Control h start)
    (caller : h.link = (Attached.Route.height p).link) (hash : Hash) :
    ∃ root t n b, ∃ run : Passage h hash l start root t n b,
      Retry h hash start t (n+b) ∨ Rejected h hash start t (n+b) ∨ Selected p run := by
  obtain ⟨root,t,n,b,run⟩ := a.pass control hash
  refine ⟨root,t,n,b,run,?_⟩
  rcases run.result.outcome with miss|stop|⟨u,k,eq,win⟩
  · exact .inl (run.retry caller miss)
  · exact .inr (.inl (run.reject caller stop))
  exact .inr (.inr (run.selected caller win eq))

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
