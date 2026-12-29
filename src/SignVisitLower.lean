import SignVisitCharge
import SignRouteTipBegin
import SignMenuRouteFirst

/-! Join the lower call loop to the paid scan. The executable
supplies each offer limit. Search work excludes callback HASHes. -/
namespace Alias29.U2752.Signer.Scan.VisitData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Attached (Layer)
open Attached.Route (Request Report Ring Retry First Calls allowance height)
open Attached.Route.LowerCall (Leaves Search safe_words)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry tree old s t u : MachineState} {h : Hash} {mark : Mark}
  {p : Place} {n b j k : Nat} {a : BitVec 256} {st : St}
  {input : ShrincsGolf.Input legacy2752.sizes .sign}

theorem Path.append (front : Path h s t j) (back : Path h t u k) : Path h s u (j+k) := by
  induction back with
  | refl => exact front
  | steps run e ih => exact ih.steps e
  | hash run op mode ok ih =>
    rw [← Nat.add_assoc]
    exact ih.hash op mode ok

theorem storage (x : Word) (hx : region x) : RingRows.Storage x := by
  unfold RingRows.Storage
  rcases hx with ((heap|table)|cell)|payload
  · exact .inr (.inl ⟨by omega,by omega⟩)
  · exact .inr (.inr (by omega))
  · obtain ⟨lo,hi⟩ := cell.bounds
    exact .inl ⟨lo,by omega⟩
  · exact .inr (.inr payload)

structure Work where
  leaves : Layer → Nat
  seek : Layer → Nat

def Work.budget (w : Work) (l : Layer) :=
  w.leaves l + Attached.Route.LowerCall.Tip.blocks l + w.seek l + (LowerFrames.offers l).toNat

def Work.total (w : Work) :=
  (w.leaves .ht2 + w.seek .ht2) + (w.leaves .ht1 + w.seek .ht1) +
    (w.leaves .ht0 + w.seek .ht0)

theorem Work.price (w : Work) : allowance w.budget 0 = w.total + 3316765 := by
  have slots : (LowerFrames.offers .ht2).toNat + (LowerFrames.offers .ht1).toNat +
      (LowerFrames.offers .ht0).toNat = 3316760 := by decide
  have first : Attached.Route.LowerCall.Tip.blocks .ht2 +
      Attached.Route.LowerCall.Tip.blocks .ht1 +
      Attached.Route.LowerCall.Tip.blocks .ht0 = 5 := by decide
  unfold allowance Work.budget Work.total
  omega

/-- Each request supplies the actual row and shifted tree index. The
search and the leaf invariant may depend on that request. -/
def Runs (h : Hash) (entry tree old : MachineState) (mark : Mark) (p : Place)
    (n b : Nat) (w : Work) :=
  ∀ {d l s}, Request region old d p n b l s → Data entry tree s mark →
    ∃ L I, Leaves h l s L (w.leaves l) ∧ Search h p l
      (Attached.Route.LowerCall.Tip.Rest h l s L (w.seek l) I)

theorem Runs.bodies {w : Work} (r : Runs h entry tree old mark p n b w) :
    Bodies h entry tree old mark p n b w.budget := by
  intro d l reqState req info
  obtain ⟨L,I,leaves,search⟩ := r req info
  obtain ⟨t,k,path,hk,report,_⟩ :=
    Attached.Route.LowerCall.Tip.run req safe_words info.counts leaves search
  obtain ⟨o,run⟩ := path.piece (post := Report region p l reqState) report
  exact ⟨o,run.weaken hk le_rfl⟩

def menuPrice (p : Place) := RingRows.price (height p).value.toNat 44 + 49

theorem menu_price (p : Place) :
    menuPrice p = match height p with
      | .four => 780192
      | .five => 794023
      | .six => 807342 := by
  unfold menuPrice
  cases height p <;> decide +kernel

#print axioms Work.price
#print axioms Runs.bodies
#print axioms menu_price
end Alias29.U2752.Signer.Scan.VisitData
