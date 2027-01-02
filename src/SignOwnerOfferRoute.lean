import SignOwnerOfferFrame
import SignOwnerOfferRun

/-! Account for the concrete owner callback. No credit executes the
short return without a HASH. An issued offer follows its actual reply.
A miss records the owner stage and a stop closes execution. -/
namespace Alias29.U2752.Signer.Scan.VisitData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Stores Stores.OwnerOffer
open Attached hiding count
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {s t u entry tree old decoded : MachineState} {q : Hash}
  {p : Place} {mark : Mark} {n b : Nat} {h : Tree} {st : St}
  {ready : OfferReady entry tree mark old decoded p n b h s}

def offerFee (s : MachineState) := if count s = 0 then 0 else 1

/-- Distinguish the three real routes to an owner retry. -/
inductive Declined (ready : OfferReady entry tree mark old decoded p n b h s)
    (q : Hash) (t : MachineState) : Prop where
  | empty (none : count s = 0) (run : RingRows.Run q s t 0)
      (back : Callback.Back h t 0) (base : t.getReg .x2 = s.getReg .x2)
      (regs : OwnerOffer.regs t = OwnerOffer.regs s) (mem : t.mem = s.mem)
  | last (i : Issued entry tree mark old decoded p n b h q s t)
      (no : Callback.status s (q (query s)) = 0) (last : count t = 0)
      (back : Callback.Back h t 0)
  | veto (i : Issued entry tree mark old decoded p n b h q s t)
      (yes : Callback.status s (q (query s)) = 1) (bad : Callback.Veto s)
      (back : Callback.Back h t 0)

theorem Declined.path (d : Declined ready q t) :
    RingRows.Run q s t (offerFee s) ∧ Callback.Back h t 0 ∧ Route.RetryFrame region b s t := by
  unfold offerFee
  cases d with
  | empty none run back base _ mem =>
    rw [if_pos none]
    have frame : Route.Frame region s t := fun x _ => congrFun mem x
    exact ⟨run,back,frame.for_retry base⟩
  | last i _ _ back | veto i _ _ back =>
    rw [if_neg i.more]
    exact ⟨i.run,back,i.done.route_frame.for_retry (i.base.trans ready.base.symm)⟩

theorem Declined.retry (d : Declined ready q t)
    (live : Live entry q mark (inv entry q mark) (n+1) (b+1) st old) :
    Piece image q (Route.OwnerRetry entry q mark (memory entry mark) n b st p) t 0 := by
  obtain ⟨_,⟨pc,miss⟩,frame⟩ := d.path
  exact ready.toSaved.owner_failed live (supported _ _) frame (.back (pc.trans ready.caller) miss)

/-- A continuing endpoint retains either the actual reason for the
retry or the full post-callback data used by search and opening. -/
inductive OfferPost (ready : OfferReady entry tree mark old decoded p n b h s)
    (q : Hash) (st : St) (u : MachineState) : Prop where
  | retry (t : MachineState) (d : Declined ready q t)
      (next : Route.OwnerRetry entry q mark (memory entry mark) n b st p u)
  | resume (i : Issued entry tree mark old decoded p n b h q s u)
      (no : Callback.status s (q (query s)) = 0) (more : count u ≠ 0)
      (go : Callback.Resume h s u)
  | select (i : Issued entry tree mark old decoded p n b h q s u)
      (yes : Callback.status s (q (query s)) = 1) (ok : ¬ Callback.Veto s)
      (back : Callback.Back h u 1) (children : Children s (regs s) u)

theorem Declined.finish (d : Declined ready q t)
    (live : Live entry q mark (inv entry q mark) (n+1) (b+1) st old) :
    Piece image q (OfferPost ready q st) t 0 :=
  (d.retry live).bind (c := 0) (fun _ next => ⟨0,.next (.retry t d next)⟩)

/-- Consume an issued endpoint exactly once. In particular this
theorem also applies to a callback reached by a preceding root scan. -/
theorem Issued.finish (i : Issued entry tree mark old decoded p n b h q s t)
    (live : Live entry q mark (inv entry q mark) (n+1) (b+1) st old) :
    Piece image q (OfferPost i.start q st) t 0 := by
  have done := i.done
  cases done.exit with
  | stop _ back => exact Route.owner_stopped q (back.1.trans i.start.caller) back.2
  | last no last back => exact Declined.finish (.last i no (done.debit.trans last) back) live
  | veto yes bad back => exact Declined.finish (.veto i yes bad back) live
  | resume no more go =>
    exact ⟨0,.next (.resume i no (by rw [done.debit]; exact more) go)⟩
  | select yes ok back children => exact ⟨0,.next (.select i yes ok back children)⟩

/-- The HT0 result controls the return. The only required child
validity premise concerns an offer that has credit left. -/
theorem OfferReady.dispatch (r : OfferReady entry tree mark old decoded p n b h s)
    (live : Live entry q mark (inv entry q mark) (n+1) (b+1) st old)
    (valid : count s ≠ 0 → Pair (regs s)) :
    Piece image q (OfferPost r q st) s (offerFee s) := by
  unfold offerFee
  by_cases none : count s = 0
  · rw [if_pos none]
    obtain ⟨t,run,back,base,regs,mem⟩ := Callback.unpaid r.pc r.ctrl r.link none q
    refine (run.piece (post := Eq t) rfl).bind (c := 0) ?_
    rintro _ rfl
    exact Declined.finish (.empty none run back base regs mem) live
  rw [if_neg none]
  obtain ⟨t,run,done⟩ := Callback.issued r.pc r.ctrl r.link r.base none (valid none) r.ht0 q
  have i := r.after none run done
  refine (run.piece (post := Eq t) rfl).bind (c := 0) ?_
  rintro _ rfl
  exact i.finish live

end Alias29.U2752.Signer.Scan.VisitData
