import SignMenuRouteFrame

/-! Retain decoded data across the real path, reveal and next-call
instructions. Only the tree bodies supply the return records. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Stores.Owner (Height)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {A : Word → Prop} {old decoded s t u : MachineState} {p : Place}
  {n b : Nat} {l : Layer} {r k : Nat} {pairs : Lower.Pairs}

open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark)
open Alias29.Contest Alias29.SignRetry
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price
variable {entry : MachineState} {q : Hash} {a : BitVec 256} {mark : Mark} {inv : Invariant} {st : St}

private theorem decoded_height (pay : Paying s t (2^25 - (n+1)) a p)
    (base : t.getReg .x2 = 0x18d0) (run : Steps image t 310 424 u) :
    u.getMem 4376 = (height p).value := by
  rw [Stores.attached_eq pay.pc base run]
  let d := Stores.pay.res.toState (Stores.save.res.toState t)
  let z := Images.Fields.suffix0 0x16dc d
  have code : Images.Fields.Here image 0x16dc :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have ret := (Images.Fields.part0 code d rfl).2
  have x2 : z.getReg .x2 = d.getReg .x2 := congrArg (fun x => x.2.1) ret.2
  have state : z.getReg .x2 = 0x18d0 := x2.trans base
  have keep : (Stores.profile.res.toState z).getMem 4376 = z.getMem 4376 := by
    apply Result.toState_getMem_frame
    simp only [Stores.profile.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl) <;> simp only [Addr.eval,E.eval,state] <;> decide
  refine keep.trans ?_
  change 6#64 - ((if BitVec.ult (t.getReg .x16) 960 then 1 else 0) +
    (if BitVec.ult (t.getReg .x12) 312 then 1 else 0)) = _
  simp only [pay.args.column,pay.args.row,BitVec.ult,decide_eq_true_eq,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : p.2.1.val < 2^64),
    Nat.mod_eq_of_lt (by omega : p.2.2.2.val < 2^64),
    show (960 : Word).toNat = 960 from rfl,show (312 : Word).toNat = 312 from rfl,height]
  split_ifs <;> rfl

private theorem attached_keep (hit : AttachedEntry entry q s u n b a p)
    (x : Word) (hx : Retained x) : u.getMem x = s.getMem x := by
  rcases hx with inside|high
  · refine (hit.memory x ?_).trans ((reply_frame s a).mem x ?_)
    · refine ⟨?_,?_⟩
      · unfold Images.Fields.Outside; omega
      · simp only [List.mem_cons,List.not_mem_nil,or_false]
        rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact absurd inside (by decide)
    · refine ⟨?_,?_,.inr (by omega)⟩ <;> rintro rfl <;> exact absurd inside (by decide)
  · exact hit.keep x (.inl (.inr high))

theorem begin_requests_framed (support : ∀ x, A x → Retained x)
    (live : Live entry q mark inv (n+1) (b+1) st s)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) s)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying s t (2^25 - (n+1)) a p)
    (heap : HT3.Children s) :
    ∃ u v steps cycles, Steps image t steps cycles v ∧ steps ≤ 5833 ∧ cycles ≤ 6058 ∧
      AttachedEntry entry q s u n b a p ∧ HT3.Output p.2.2.2.val u v ∧
      Steps image t 310 424 u ∧ PathData.Table u ∧ HT3.PathFrame u v ∧
      Request A s u p n b .ht2 v := by
  obtain ⟨u,r,hit,params⟩ := live.menu_parameters input high select pay
  have table : PathData.Table u := (PathData.loaded input).transfer fun x lx _ =>
    (hit.keep x (.inl (.inr (by omega)))).trans (high x (by omega))
  have base := (pay.keep .x2 (by decide)).trans live.target.state
  have loaded : Saved A s u p n b u :=
    ⟨⟨hit.base,hit.paid,fun _ => hit.counter,hit.row,hit.pair,hit.bit,hit.keep⟩,
      fun x hx => attached_keep hit x (support x hx),fun _ _ => rfl,hit.coords,
      decoded_height pay base r,params,table⟩
  obtain ⟨v,j,c,w,lim,cost,out,preserved⟩ := HT3.to_ht2_framed hit.pc hit.base p.2.2.2.isLt
    hit.coords.row hit.coords.cursor (hit.heap heap) table.top
  have f := Frame.top support out
  refine ⟨u,v,_,_,r.trans w,by omega,by omega,hit,out,r,table,preserved,loaded.move f out.base,
    out.pc,out.link,?_,out.pad,out.path⟩
  rw [index_word f]
  exact out.index

theorem begin_requests (support : ∀ x, A x → Retained x)
    (live : Live entry q mark inv (n+1) (b+1) st s)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) s)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying s t (2^25 - (n+1)) a p)
    (heap : HT3.Children s) :
    ∃ u v steps cycles, Steps image t steps cycles v ∧ steps ≤ 5833 ∧ cycles ≤ 6058 ∧
      AttachedEntry entry q s u n b a p ∧ HT3.Output p.2.2.2.val u v ∧
      Request A s u p n b .ht2 v := by
  obtain ⟨u,v,j,c,walk,cap,cost,hit,out,_,_,_,req⟩ :=
    begin_requests_framed support live input high select pay heap
  exact ⟨u,v,j,c,walk,cap,cost,hit,out,req⟩

structure Ring (A : Word → Prop) (old decoded : MachineState) (p : Place)
    (n b : Nat) (s : MachineState) : Prop extends Saved A old decoded p n b s where
  pc : s.pc = 0x69cc
  cursor : s.getMem 0x1908 = HT3.dst (Route.cursor p .ht0 + depth p .ht0)

def Following (A : Word → Prop) (old decoded : MachineState) (p : Place) (n b : Nat) :
    Layer → MachineState → Prop
  | .ht2 => Request A old decoded p n b .ht1
  | .ht1 => Request A old decoded p n b .ht0
  | .ht0 => Ring A old decoded p n b

theorem advance (support : ∀ x, A x → Retained x)
    (prev : Saved A old decoded p n b s)
    (out : Handoff l (row p l) (cursor p l) pairs s t) :
    Following A old decoded p n b l t := by
  have f := Frame.handoff support out
  have next := prev.move f out.base
  cases l with
  | ht2 | ht1 =>
    obtain ⟨pc,link,index,pad⟩ := out.next
    refine ⟨next,pc,link,?_,pad,out.cursor⟩
    rw [index_word f]
    exact index
  | ht0 => exact ⟨next,out.next,out.cursor⟩

theorem Report.path (back : Report A p l s t) (support : ∀ x, A x → Retained x)
    (req : Request A old decoded p n b l s) (hit : t.getReg .x10 = 1) :
    ∃ u j c pairs, Steps image t j c u ∧ j ≤ stepBound l (row p l) ∧
      c ≤ cycleBound l (row p l) ∧ Handoff l (row p l) (cursor p l) pairs t u ∧
      Following A old decoded p n b l u := by
  have prev := req.toSaved.move back.frame back.base
  obtain ⟨cur,pairs,pick⟩ := back.selected hit
  obtain ⟨u,j,c,w,lim,cost,out⟩ := (pick.inputs prev (cur.trans req.cursor)).handoff back.back hit
  exact ⟨u,j,c,pairs,w,lim,cost,out,advance support prev out⟩

theorem Ring.seek (ring : Ring A old decoded p n b s) (h : Hash) :
    ∃ t, RingRows.Run h s t (RingRows.price (height p).value.toNat 44) ∧
      Stores.Menu.AtSeek (height p) s t :=
  Stores.Menu.to_seek h ring.parameters ring.pc ring.base ring.height

#print axioms begin_requests_framed
#print axioms begin_requests
#print axioms Report.path
#print axioms Ring.seek
end Alias29.U2752.Signer.Scan.Attached.Route
