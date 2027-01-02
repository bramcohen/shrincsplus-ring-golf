import Uniform2752NonceSixBids
import Uniform2752ReaderBalance

/-! NonceSixBids2752. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Outer.Joint.ExtMeter Outer.Joint.ExtMeterB
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
variable {sz : Sizes} {K : Type}
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Suffix

open Outer.Joint.ExtMeterB.Seed
namespace SixBids

variable (j : Query) {a b : Proposal sz K}

theorem proposed_ok (h : Better a b) (s : Snapshot sz K) :
    Improves (proposed j a s) (proposed j b s) := by
  rcases s with _ | ⟨⟨pg,es⟩,rel⟩
  · exact quiet 11
  cases pg with
  | done | sign => exact quiet 0
  | ask r k =>
    rw [proposed,proposed]
    split_ifs <;> first | exact quiet _ | exact h es rel r

theorem rejected (c : Proposal sz K) (e : ℕ) (s : Snapshot sz K)
    (no : ¬ (proposed j c s).rate.k ≤ e + 1) :
    act j (fun _ => c) e s = blank 0 := by
  have fit₀ : (silentBid 0).rate.k ≤ e + 1 := Nat.succ_pos _
  have fit₆ : (silentBid 6).rate.k ≤ e + 1 := Nat.succ_pos _
  have fit₁₁ : (silentBid 11).rate.k ≤ e + 1 := Nat.zero_le _
  rcases s with _ | ⟨⟨pg,es⟩,rel⟩
  · exact (no fit₁₁).elim
  cases pg with
  | done | sign => rfl
  | ask r k =>
    rw [proposed] at no
    rw [act]
    split_ifs at no ⊢ <;> first | rfl | contradiction | exact (no fit₆).elim

structure Gains (u v : Outer.Joint.ExtMeterB.StepChoice Unit) : Prop where
  ticks : u.rate.k = v.rate.k
  fee : u.rate.fee ≤ v.rate.fee
  mark : u.mark = v.mark

theorem act_ok (h : Better a b) (e : ℕ) (s : Snapshot sz K) :
    Gains (act j (fun _ => a) e s) (act j (fun _ => b) e s) := by
  have p := proposed_ok j h s
  by_cases ok : (proposed j a s).rate.k ≤ e + 1
  · have ok' := ok
    rw [p.ticks] at ok'
    rw [act_proposed j a e s ok,act_proposed j b e s ok']
    refine ⟨p.ticks,p.fee,?_⟩
    rw [Bid.guard _ p.before, Bid.guard _ p.after, p.target]
  · have bad := ok
    rw [p.ticks] at bad
    rw [rejected j a e s ok,rejected j b e s bad]
    exact ⟨rfl,le_rfl,rfl⟩

#print axioms proposed_ok
#print axioms rejected
#print axioms act_ok
end SixBids
end
end Uniform2754.Compiler.Tape.ReaderService
