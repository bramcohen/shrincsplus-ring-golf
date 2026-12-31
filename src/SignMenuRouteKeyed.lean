import SignMenuRoutePaid
import SignRouteOfferFrame

/-! The seed words at 16 and 24 survive from the live scan to every
lower call. Neither the attached entry, the HT3 descent, a lower tree
body (`Preserved`), nor the hand-off to the next tree writes them. So
a lower-call price may depend on the seed of the live state. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {A : Word → Prop} {old decoded s t u : MachineState} {p : Place}
  {n b : Nat} {l : Layer} {r k : Nat} {pairs : Lower.Pairs}

open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark)
open Alias29.Contest Alias29.SignRetry Alias29.Images
open PaidSign (Piece)
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {entry : MachineState} {q : Hash} {a : BitVec 256} {mark : Mark}
  {P : Projection} {st : St} {post : MachineState → Prop} {rest : Nat} {budget : Layer → Nat}

/-- The seed words of `old` are still in place. -/
def Keyed (old s : MachineState) : Prop := s.getMem 16 = old.getMem 16 ∧ s.getMem 24 = old.getMem 24

theorem Keyed.trans (x : Keyed old s) (y : Keyed s t) : Keyed old t :=
  ⟨y.1.trans x.1,y.2.trans x.2⟩

theorem Keyed.key (x : Keyed old s) : s.getMem 24 ++ s.getMem 16 = old.getMem 24 ++ old.getMem 16 := by
  rw [x.1,x.2]

theorem keyed_preserved (f : LowerCall.Preserved s t) : Keyed s t :=
  ⟨f 16 (.inl ⟨by decide,by decide⟩),f 24 (.inl ⟨by decide,by decide⟩)⟩

theorem keyed_output (out : HT3.Output r s t) : Keyed s t :=
  ⟨out.frame 16 ⟨.inl (by decide),by decide⟩,out.frame 24 ⟨.inl (by decide),by decide⟩⟩

theorem keyed_handoff (out : Handoff l r k pairs s t) : Keyed s t := by
  have mark : 0x58000 ≤ markBase l := by cases l <;> decide
  constructor
  · apply out.frame
    refine ⟨⟨.inl (by decide),?_⟩,by decide,.inl (by have : (16 : Word).toNat = 16 := rfl; omega)⟩
    cases l <;> decide
  · apply out.frame
    refine ⟨⟨.inl (by decide),?_⟩,by decide,.inl (by have : (24 : Word).toNat = 24 := rfl; omega)⟩
    cases l <;> decide

theorem keyed_attached {n' k' : Nat} (hit : AttachedEntry entry q s u n' k' a p) : Keyed s u := by
  constructor
  · refine (hit.memory 16 ⟨by unfold Fields.Outside; decide,by decide⟩).trans
      ((reply_frame s a).mem 16 ⟨by decide,by decide,.inl (by decide)⟩)
  · refine (hit.memory 24 ⟨by unfold Fields.Outside; decide,by decide⟩).trans
      ((reply_frame s a).mem 24 ⟨by decide,by decide,.inl (by decide)⟩)

/-- `begin_requests`, with the seed words carried to the first request. -/
theorem begin_requests_keyed (support : ∀ x, A x → Retained x)
    {inv : Invariant} (live : Live entry q mark inv (n+1) (b+1) st s)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) s)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying s t (2^25 - (n+1)) a p)
    (heap : HT3.Children s) :
    ∃ u v steps cycles, Steps image t steps cycles v ∧ steps ≤ 5833 ∧ cycles ≤ 6058 ∧
      AttachedEntry entry q s u n b a p ∧ HT3.Output p.2.2.2.val u v ∧
      Request A s u p n b .ht2 v ∧ Keyed s v := by
  obtain ⟨u,v,j,c,walk,cap,cost,hit,out,_,_,_,req⟩ :=
    begin_requests_framed support live input high select pay heap
  exact ⟨u,v,j,c,walk,cap,cost,hit,out,req,(keyed_attached hit).trans (keyed_output out)⟩

/-- A call charge that may use the seed words of `old`. -/
def Calls.keyed (q : Hash) (budget : Layer → Nat) (A : Word → Prop) (old : MachineState)
    (p : Place) (n b : Nat) :=
  ∀ {decoded l s}, Request A old decoded p n b l s → Keyed old s →
    Piece image q (fun t => Report A p l s t ∧ LowerCall.Preserved s t) s (budget l)

private theorem closed_or_done' {test : MachineState → Prop} (run : Piece image q test s 0)
    (done : ∀ t, test t → post t) : Piece image q post s rest := by
  have finish : Piece image q post s (0+0) :=
    run.bind (fun t ht => ⟨0,.next (done t ht)⟩)
  obtain ⟨o,r⟩ := finish
  exact ⟨o,r.weaken (Nat.zero_le rest) le_rfl⟩

/-- `Report.finish`, passing the seed words on to the following call. -/
theorem Report.finish_keyed (back : Report A p l s t) (req : Request A old decoded p n b l s)
    (key : Keyed old s) (kept : LowerCall.Preserved s t)
    (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A)
    (retry : ∀ t, Retry entry q mark P n b st p l t → post t)
    (hit : ∀ u, Following A old decoded p n b l u → Keyed old u → Piece image q post u rest) :
    Piece image q post t rest := by
  rcases back.tag with selected|miss|stop
  · obtain ⟨u,_,_,_,path,_,_,out,next⟩ := back.path stable.bounds req selected
    obtain ⟨_,tail⟩ := hit u next ((key.trans (keyed_preserved kept)).trans (keyed_handoff out))
    exact ⟨_,.steps path tail⟩
  · exact closed_or_done' (back.failed req live stable miss) retry
  · exact closed_or_done' (stopped_piece back.back stop q) (fun _ h => h.elim)

theorem traverse_keyed (req : Request A old decoded p n b .ht2 s) (key : Keyed old s)
    (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A) (calls : Calls.keyed q budget A old p n b)
    (retry : ∀ l t, Retry entry q mark P n b st p l t → post t)
    (ring : ∀ t, Ring A old decoded p n b t → Piece image q post t rest) :
    Piece image q post s (allowance budget rest) := by
  unfold allowance
  refine (calls req key).bind (fun _ out2 =>
    out2.1.finish_keyed req key out2.2 live stable (retry _) ?_)
  intro u one k1
  have ht1 : Request A old decoded p n b .ht1 u := one
  refine (calls ht1 k1).bind (fun _ out1 =>
    out1.1.finish_keyed ht1 k1 out1.2 live stable (retry _) ?_)
  intro v zero k0
  have ht0 : Request A old decoded p n b .ht0 v := zero
  exact (calls ht0 k0).bind (fun _ out0 =>
    out0.1.finish_keyed ht0 k0 out0.2 live stable (retry _) (fun t r _ => ring t r))

theorem visit_keyed (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) old)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying old s (2^25 - (n+1)) a p)
    (heap : HT3.Children old)
    (calls : Calls.keyed q budget A old p n b)
    (retry : ∀ l t, Retry entry q mark P n b st p l t → post t)
    (ring : ∀ d t, AttachedEntry entry q old d n b a p →
      Ring A old d p n b t → Piece image q post t rest) :
    Piece image q post s (allowance budget rest) := by
  obtain ⟨d,_,_,_,path,_,_,hit,_,req,key⟩ :=
    begin_requests_keyed stable.bounds live input high select pay heap
  obtain ⟨_,tail⟩ := traverse_keyed req key live stable calls retry (fun t r => ring d t hit r)
  exact ⟨_,.steps path tail⟩

#print axioms keyed_preserved
#print axioms keyed_output
#print axioms keyed_handoff
#print axioms keyed_attached
#print axioms begin_requests_keyed
#print axioms Report.finish_keyed
#print axioms traverse_keyed
#print axioms visit_keyed
end Alias29.U2752.Signer.Scan.Attached.Route
