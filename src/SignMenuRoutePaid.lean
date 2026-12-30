import SignMenuRoutePath

/-! Combine the three lower tree reports with the signer result tests,
path writes, reveals and retry logic. The callbacks cover tree bodies,
up to and including their own return instructions. -/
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
open PaidSign (Piece)
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {entry : MachineState} {q : Hash} {a : BitVec 256} {mark : Mark}
  {P : Projection} {st : St} {post : MachineState → Prop} {rest : Nat}

/-- The exact counter, failure layer and tape at a continuing miss. -/
def Retry (entry : MachineState) (q : Hash) (mark : Mark) (P : Projection) (n b : Nat)
    (st : St) (p : Place) (l : Layer) : MachineState → Prop :=
  let a := q (SaltWire.index entry q (2^25 - (n+1)))
  let next : St := ((p,stage l)::st.1,Function.update st.2 (Refresh.pos (2^25) n) a)
  after entry q mark (withMemory entry q P) n b (.retry next)

theorem Report.failed (back : Report A p l s t) (req : Request A old decoded p n b l s)
    (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A) (miss : t.getReg .x10 = 0) :
    Piece image q (Retry entry q mark P n b st p l) t 0 := by
  have prev := req.toSaved.move back.frame back.base
  have ptr : pointers t p l := by
    cases l with
    | ht2 => exact prev.row
    | ht1 => exact ⟨prev.pair,prev.bit⟩
    | ht0 => trivial
  have frame : ∀ x, RetryWord x ∨ Bitmap.Region x ∨ A x →
      (out t (missPC l)).getMem x = old.getMem x := by
    intro x hx
    rcases hx with retry|history|extra
    · exact prev.keep x (.inl retry)
    · exact prev.keep x (.inr history)
    · exact prev.extra x extra
  obtain ⟨_,tail⟩ := live.failed_memory stable (failure_site ptr)
    back.base prev.paid prev.index frame
  exact ⟨_,.steps (missed back.back miss) tail⟩

private theorem closed_or_done {test : MachineState → Prop} (run : Piece image q test s 0)
    (done : ∀ t, test t → post t) : Piece image q post s rest := by
  have finish : Piece image q post s (0+0) :=
    run.bind (fun t ht => ⟨0,.next (done t ht)⟩)
  obtain ⟨o,r⟩ := finish
  exact ⟨o,r.weaken (Nat.zero_le rest) le_rfl⟩

theorem Report.finish (back : Report A p l s t) (req : Request A old decoded p n b l s)
    (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A)
    (retry : ∀ t, Retry entry q mark P n b st p l t → post t)
    (hit : ∀ u, Following A old decoded p n b l u → Piece image q post u rest) :
    Piece image q post t rest := by
  rcases back.tag with selected|miss|stop
  · obtain ⟨u,_,_,_,path,_,_,_,next⟩ := back.path stable.bounds req selected
    obtain ⟨_,tail⟩ := hit u next
    exact ⟨_,.steps path tail⟩
  · exact closed_or_done (back.failed req live stable miss) retry
  · exact closed_or_done (stopped_piece back.back stop q) (fun _ h => h.elim)

/-- A call starts at treePC, with the real shifted input and link.
The entry predicate allows separate charges for each tree. -/
def Calls (q : Hash) (budget : Layer → Nat) (A : Word → Prop) (old : MachineState)
    (p : Place) (n b : Nat) :=
  ∀ {decoded l s}, Request A old decoded p n b l s →
    Piece image q (Report A p l s) s (budget l)

def allowance (budget : Layer → Nat) (rest : Nat) :=
  budget .ht2 + (budget .ht1 + (budget .ht0 + rest))

variable {budget : Layer → Nat}

theorem Calls.of_run (bodies : ∀ {decoded l s}, Request A old decoded p n b l s →
    ∃ t k, RingRows.Run q s t k ∧ k ≤ budget l ∧ Report A p l s t) :
    Calls q budget A old p n b := by
  intro d l s req
  obtain ⟨_,_,path,bound,report⟩ := bodies req
  obtain ⟨o,r⟩ := path.piece (post := Report A p l s) report
  exact ⟨o,r.weaken bound le_rfl⟩

theorem traverse (req : Request A old decoded p n b .ht2 s)
    (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A) (calls : Calls q budget A old p n b)
    (retry : ∀ l t, Retry entry q mark P n b st p l t → post t)
    (ring : ∀ t, Ring A old decoded p n b t → Piece image q post t rest) :
    Piece image q post s (allowance budget rest) := by
  unfold allowance
  refine (calls req).bind (fun _ out2 => out2.finish req live stable (retry _) ?_)
  intro u one
  have ht1 : Request A old decoded p n b .ht1 u := one
  refine (calls ht1).bind (fun _ out1 => out1.finish ht1 live stable (retry _) ?_)
  intro v zero
  have ht0 : Request A old decoded p n b .ht0 v := zero
  exact (calls ht0).bind (fun _ out0 => out0.finish ht0 live stable (retry _) ring)

theorem visit (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) old)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying old s (2^25 - (n+1)) a p)
    (heap : HT3.Children old)
    (calls : Calls q budget A old p n b)
    (retry : ∀ l t, Retry entry q mark P n b st p l t → post t)
    (ring : ∀ d t, AttachedEntry entry q old d n b a p →
      Ring A old d p n b t → Piece image q post t rest) :
    Piece image q post s (allowance budget rest) := by
  obtain ⟨d,_,_,_,path,_,_,hit,_,req⟩ := begin_requests stable.bounds live input high select pay heap
  obtain ⟨_,tail⟩ := traverse req live stable calls retry (fun t r => ring d t hit r)
  exact ⟨_,.steps path tail⟩

theorem to_ring (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) old)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying old s (2^25 - (n+1)) a p)
    (heap : HT3.Children old)
    (calls : Calls q budget A old p n b) :
    Piece image q (fun t =>
      (∃ d, AttachedEntry entry q old d n b a p ∧ Ring A old d p n b t) ∨
      (∃ l, Retry entry q mark P n b st p l t)) s (allowance budget 0) :=
  visit live stable input high select pay heap calls
    (fun l _ out => .inr ⟨l,out⟩)
    (fun d _ hit r => ⟨0,.next (.inl ⟨d,hit,r⟩)⟩)

theorem to_seek (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) old)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying old s (2^25 - (n+1)) a p)
    (heap : HT3.Children old)
    (calls : Calls q budget A old p n b) :
    Piece image q (fun t =>
      (∃ d w, AttachedEntry entry q old d n b a p ∧ Ring A old d p n b w ∧
        Stores.Menu.AtSeek (height p) w t) ∨
      (∃ l, Retry entry q mark P n b st p l t)) s
      (allowance budget (RingRows.price (height p).value.toNat 44)) := by
  refine visit live stable input high select pay heap calls (fun l _ out => .inr ⟨l,out⟩) ?_
  intro d w hit r
  obtain ⟨_,path,last⟩ := r.seek q
  exact path.piece (.inl ⟨d,w,hit,r,last⟩)

#print axioms Report.failed
#print axioms Report.finish
#print axioms Calls.of_run
#print axioms traverse
#print axioms visit
#print axioms to_ring
#print axioms to_seek
end Alias29.U2752.Signer.Scan.Attached.Route
