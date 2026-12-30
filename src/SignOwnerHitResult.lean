import SignOwnerHitPath

/-! Connect a real first-pass root hit to the typed owner callback.
For a continuing reply, recover the saved walk and the suspended row.
For a terminal reply, keep its status, veto and child data. -/

namespace Alias29.U2752.Signer.Scan.VisitData.FirstOffers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Stores Stores.OwnerOffer
open Stores.Owner.Heap.Seek
open Attached hiding count
open _root_.Alias29.U2752.Signer.Scan.VisitData.OwnerLoop (Context)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {entry tree old decoded s t u v : MachineState} {q : Hash} {mark : Mark}
  {p : Place} {n b : Nat} {st : St} {d : Nat → Nat} {a : BitVec 256}

abbrev site (p : Place) := treeOf (Route.height p)
abbrev atOffer (p : Place) (s : MachineState) := offer (Route.height p) s

theorem ready (c : Context entry tree mark old decoded p n b s) :
    OfferReady entry tree mark old decoded p n b (site p) (atOffer p s) :=
  offer_ready c.toSaved c.control c.data rfl (tree_link _) rfl rfl rfl (fun _ _ => rfl)

theorem afterWalk (c : Context entry tree mark old decoded p n b s)
    (path : Owner.Heap.Seek.Path (Route.height p) q s t) : Context entry tree mark old decoded p n b t := by
  have f := path.walk (supported entry mark).bounds
  exact ⟨c.toSaved.move f.frame (f.base.trans c.base),
    c.data.move (fun x hx => f.frame x (.inr (.inr (.inl hx)))),
    f.ctrl.trans c.control.ctrl,f.link.trans c.control.link⟩

inductive Finish (entry tree : MachineState) (mark : Mark) (old decoded : MachineState)
    (p : Place) (n b : Nat) (q : Hash) (t : MachineState) : Prop
  | full {d : Nat → Nat} {i : Nat} (c : Context entry tree mark old decoded p n b t)
      (node : Saturated (Route.height p) t d i)
  | decline {s : MachineState} {d : Nat → Nat}
      (c : Context entry tree mark old decoded p n b s)
      (hit : RootHit (Route.height p) s d) (call : Dispatch (Route.height p) q s t)
      (out : Declined (ready c) q t)
  | stop {s : MachineState} {d : Nat → Nat}
      (hit : RootHit (Route.height p) s d) (call : Dispatch (Route.height p) q s t)
      (issued : Issued entry tree mark old decoded p n b (site p) q (atOffer p s) t)
      (four : Callback.status (atOffer p s) (q (query (atOffer p s))) = 4)
      (back : Callback.Back (site p) t 4)
  | select {s : MachineState} {d : Nat → Nat}
      (hit : RootHit (Route.height p) s d) (call : Dispatch (Route.height p) q s t)
      (issued : Issued entry tree mark old decoded p n b (site p) q (atOffer p s) t)
      (yes : Callback.status (atOffer p s) (q (query (atOffer p s))) = 1)
      (ok : ¬ Callback.Veto (atOffer p s))
      (back : Callback.Back (site p) t 1) (children : Children (atOffer p s) (regs (atOffer p s)) t)

theorem dispatch (c : Context entry tree mark old decoded p n b s) (q : Hash)
    (x : RootHit (Route.height p) s d) :
    ∃ t, Dispatch (Route.height p) q s t ∧
      (Finish entry tree mark old decoded p n b q t ∨
        (Context entry tree mark old decoded p n b t ∧
          Restart (Route.height p) t d ∧ credits t < credits s)) := by
  have req := ready c
  obtain ⟨t,r⟩ := x.dispatch c.control.ctrl c.control.link req.ht0 q
  refine ⟨t,r,?_⟩
  have used := r
  cases r with
  | empty none tail back base snap mem =>
    exact .inl (.decline c x used (.empty none (.steps tail) back base snap mem))
  | paid more tail done =>
    have issued := req.after more tail done
    cases done.exit with
    | stop four back => exact .inl (.stop x used issued four back)
    | last no last back =>
      exact .inl (.decline c x used (.last issued no (done.debit.trans last) back))
    | veto yes bad back => exact .inl (.decline c x used (.veto issued yes bad back))
    | select yes ok back children => exact .inl (.select x used issued yes ok back children)
    | resume _ _ go =>
      have bill := used.debit
      rw [offerFee,if_neg more] at bill
      exact .inr ⟨⟨issued.toSaved,issued.data,issued.control go⟩,used.restart x go,
        by unfold credits; omega⟩

#print axioms ready
#print axioms afterWalk
#print axioms dispatch
end Alias29.U2752.Signer.Scan.VisitData.FirstOffers
