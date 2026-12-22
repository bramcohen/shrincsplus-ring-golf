import Uniform2754LightFullAuto
import Uniform2754LightLoopBound
import Uniform2754LightTraceCheck

/-! UNTESTED. Construct one price table per width across all strips.
Retain each strip's own counts, low lanes and ticket inputs. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightPriceDigits Uniform2754.LightLiveFit

structure LiveTable where
  tags : Nat → Nat → Nat
  slots : Nat → Nat
  extra : Nat → Nat
  hits : Nat → Nat

def fitTable (q : Nat) (i : Fin 3) (d : Nat → JointStrip) : LiveTable :=
  let u := fixedWidth i
  let base := (d 0).base
  let last := (d 0).last
  let T := fun b k => (d k).counts b
  let K := fun b k => (d k).lanes b
  let prev := tailInput u q last base T K
  { tags := autoTag u q (base 0) last base T K
    slots := fitSlots u q base prev T K
    extra := fitExtra u q base prev T K
    hits := fitHits u q base prev T K }

def fittedStrip (q : Nat) (i : Fin 3) (d : Nat → JointStrip) (k : Nat) : JointStrip :=
  let f := fitTable q i d
  { d k with
    base := (d 0).base
    last := (d 0).last
    tag := f.tags
    slots := f.slots
    extra := f.extra
    hits := f.hits }

theorem fittedStrip_price (q : Nat) (i : Fin 3) (d : Nat → JointStrip) (k : Nat) :
    (fittedStrip q i d k).priceCheck q i k = true := by
  unfold JointStrip.priceCheck
  apply all_range_of_fit
  intro x lim
  exact full_auto (fixedWidth i) q (d 0).last (d 0).base
    (fun b j => (d j).counts b) (fun b j => (d j).lanes b) k x lim

#print axioms fittedStrip_price
end Uniform2754.LightNumericBill
