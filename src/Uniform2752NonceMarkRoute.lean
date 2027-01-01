import Uniform2752NonceMarkCapacity
import Uniform2752ReaderBalance

/-! NonceMarkCapacity2752. -/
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
namespace MarkCapacity

abbrev IndexAt (sz : Sizes) := List (Entry sz) × Query
abbrev Snap (sz : Sizes) := Snapshot (enlarged sz) Empty

def route : Snap sz → Fin 14 ⊕ IndexAt sz
  | none => .inl 11
  | some ((.ask q _,es),_) =>
    if (frame q).isSome then .inl 0
    else if q = padding then .inl 6
    else if (cached q es).isSome then .inl 0
    else if Form q then .inl 6
    else .inr ((Panel.strip es).map (unpackEntry (sz := sz)), q)
  | some ((.sign _ _,_),_) => .inl 0
  | some ((.done _,_),_) => .inl 0

variable (p : Desk sz) (r : IndexAt sz → Fin 14) (T : IndexAt sz → Answer → Prop)

def install : Desk sz :=
  { p with bid := fun es q => ⟨r (es,q),true,T (es,q)⟩ }

abbrev proposal := seedBid (install p r T).quote

def offer : Fin 14 ⊕ IndexAt sz → Bid
  | .inl j => silentBid j
  | .inr k => ⟨r k,true,T k⟩

theorem priced (h : Admissible r T) : Priced (install p r T).quote :=
  fun es _ q => h (es.map unpackEntry,q)

theorem offered (s : Snap sz) :
    proposed padding (proposal p r T) s = offer r T (route s) := by
  rcases s with _ | ⟨⟨pg,es⟩,rel⟩
  · rfl
  cases pg with
  | done | sign => rfl
  | ask q k =>
    simp only [proposed,proposal,route,seedBid]
    split_ifs <;> rfl

def charged (e : ℕ) (a : Bid) : Bid :=
  if a.rate.k ≤ e + 1 then a else silentBid 0

theorem act_eq (s : Snap sz) (e : ℕ) :
    act padding (fun _ => proposal p r T) e s = guarded (charged e (offer r T (route s))) := by
  rw [← offered p r T s, charged]
  split
  · exact act_proposed _ _ _ _ (by assumption)
  · rw [guard_silent]
    exact SixBids.rejected _ _ _ _ (by assumption)

theorem act_rate (U : IndexAt sz → Answer → Prop) (s : Snap sz) (e : ℕ) :
    (act padding (fun _ => proposal p r T) e s).rate =
      (act padding (fun _ => proposal p r U) e s).rate := by
  rw [act_eq,act_eq]
  cases route s with
  | inl j => rfl
  | inr k =>
    unfold charged
    have same : (offer r T (.inr k)).rate = (offer r U (.inr k)).rate := rfl
    rw [same]
    split <;> rfl

#print axioms priced
#print axioms offered
#print axioms act_eq
#print axioms act_rate
end MarkCapacity
end
end Uniform2754.Compiler.Tape.ReaderService
