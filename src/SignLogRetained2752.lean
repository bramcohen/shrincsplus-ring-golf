import SignLogCapJoined2752
import SignLogTargetPaid2752

/-! See SignLogRetained2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open PathWire (profile observed)
open PathWire.Selected (Offer Opp Tail)
open Stores.OwnerOffer (query)
open Stores.OwnerOffer.Callback (Done)
open Uniform2752.Digest (Accepted pick layout good)
open Uniform2752.GiveUp.Phys.LogCapPrefix
open Verifier.Descriptors (profileIndex)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
attribute [local irreducible] msg Alias29.Contest.SaltWire.index

theorem Paid.n_eq (x : Paid) : x.n = remFuel x.i := by
  unfold Paid.n remFuel
  omega

theorem Paid.salt_eq (x : Paid) : CapIssue.salt x.entry x.h x.n = x.r := by
  rw [x.n_eq]
  rfl

theorem Paid.reply_eq (x : Paid) :
    x.h (msg (CapIssue.salt x.entry x.h x.n).val x.m) = x.a := by
  have hi := active_i_lt x.scan.live
  have ld : Uniform2752.Loop.Loaded x.entry x.m := TargetStages.loaded x.sk x.m
  have e := Uniform2752.Loop.nonce_index (top := 2^25) ld (by decide) x.h _ (remFuel_lt hi)
  rw [show 2^25 - (remFuel x.i + 1) = x.i by rw [remFuel_add_one hi]; omega] at e
  rw [x.n_eq]
  exact congrArg x.h e

theorem Paid.acceptedAt (x : Paid) :
    ∃ a : Accepted, x.a = a.val ∧ (layout a).1.1 = x.p ∧
      (layout a).2 = Signer.TopTokens.mark x.roots (layout a).1 ∧
      profileIndex a = profile x.p := by
  have sel : pick (Signer.TopTokens.mark x.roots) x.a = some x.p :=
    (Uniform2752.GiveUp.Phys.selectPhys_some x.selected).1
  unfold pick at sel
  split at sel
  · rename_i hg
    let a : Accepted := ⟨x.a,hg⟩
    change (if (layout a).2 = Signer.TopTokens.mark x.roots (layout a).1 then
      some (layout a).1.1 else none) = some x.p at sel
    split at sel
    · rename_i hm
      have pl := Option.some.inj sel
      refine ⟨a,rfl,pl,hm,?_⟩
      rw [← pl]
      rfl
    · contradiction
  · contradiction

structure Retained (x : Paid) (d w z s i : MachineState) where
  a : Accepted
  digest : x.a = a.val
  place : (layout a).1.1 = x.p
  mark : (layout a).2 = Signer.TopTokens.mark x.roots (layout a).1
  idx : profileIndex a = profile x.p
  reply : x.h (msg (CapIssue.salt x.entry x.h x.n).val x.m) = a.val
  pr : PathWire.Prior x.p d i
  o : Opp
  call2 : pr.call2 = w
  ring : pr.ring = z
  source : ∀ j v, pr.earlier.Source x.rowIndex (observed (profile x.p) x.rowIndex s) j v →
    o.val j = HT3.value v.1 v.2
  offer : Offer s i (profileIndex a) x.rowIndex x.h (CapIssue.salt x.entry x.h x.n)
  unique : ∀ path, Tail (profileIndex a) x.rowIndex
    (observed (profileIndex a) x.rowIndex s) i path → path = o.fields (profileIndex a)

theorem Front.retained {x : Paid} {a b d w u z s t i : MachineState} {y : ℕ}
    {h : Stores.Owner.Height} {c : ℕ → ℕ}
    (f : Front x d w y u z a b) (launch : Launch x d w)
    (ready : nextReady x d w .ht0 y u) (k : Held a b s t) (p : Roots h c s t)
    (reads : OfferReads x s) (dn : Done x.caller s i (x.h (query s)))
    (hit : i.getReg .x10 = 1) : Nonempty (Retained x d w z s i) := by
  obtain ⟨A,dig,pl,mk,idx⟩ := x.acceptedAt
  have g := f.physicalOffer launch k p reads dn hit
  obtain ⟨pr,o,c2,ring,src,uniq⟩ := f.actual launch ready k g
  refine ⟨⟨A,dig,pl,mk,idx,x.reply_eq.trans dig,pr,o,c2,ring,src,?_,?_⟩⟩
  · rw [idx,x.salt_eq]
    exact g
  · rw [idx]
    exact uniq

#print axioms Paid.n_eq
#print axioms Paid.salt_eq
#print axioms Paid.reply_eq
#print axioms Paid.acceptedAt
#print axioms Front.retained
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
