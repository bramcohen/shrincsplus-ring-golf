import Uniform2752ReaderSites
import Uniform2752ReaderFee

/-! The first missing input activates a deep fee. A nongenuine cell
keeps its output target even when no input is missing. Seed forms have
already been assigned row six before this classifier runs. -/
namespace Uniform2754.Compiler.Tape.ReaderService.SitePlan
open ShrincsGolf
open Uniform2754.Menu (Answer)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Windows (floorQ)
open Outer.Joint.ExtMeter Outer.Joint.ExtMeterB.Seed
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

variable {sz : Sizes} (s : SitePlan sz)

def deepQuote (es : List (Entry sz)) (c : DCell) : Action :=
  let live := (miss (s.test es) [] c).isSome
  let target := if c.2 = gen s.base c.1 then none else some (s.base.U c.1).val
  if c.1.2.1.val = 45 ∧ c.1.2.2.2.val = 34 then .guard live target
  else if c.1.2.1.val = 45 ∧ c.1.2.2.2.val = 33 then .belowGuard live target
  else .ordinary live target

def deepPrice (l : Loc) : ℚ :=
  if l.2.1.val = 45 ∧ l.2.2.2.val = 34 then floorQ
  else if l.2.1.val = 45 ∧ l.2.2.2.val = 33 then rateV
  else Uniform2754.Menu.m

def outputLabel (l : Loc) (w : Answer) : Lab :=
  if l.2.1.val = 45 ∧ l.2.2.2.val = 34 then Bottom.guardWord w
  else Uniform2754.Menu.Transport.encode (Uniform2754.Menu.label w)

theorem deep_charge (es : List (Entry sz)) (c : DCell) :
    (s.deepQuote es c).bid.lowFee =
      if (miss (s.test es) [] c).isSome then deepPrice c.1 else 0 := by
  unfold deepQuote deepPrice
  cases (miss (s.test es) [] c).isSome <;> dsimp only <;> split_ifs <;> rfl

theorem deep_tick (es : List (Entry sz)) (c : DCell) :
    (s.deepQuote es c).bid.rate.k = 1 := by
  unfold deepQuote
  cases (miss (s.test es) [] c).isSome <;> dsimp only <;> split_ifs <;> rfl

theorem deep_output (es : List (Entry sz)) (c : DCell) (w : Answer) :
    (s.deepQuote es c).bid.target w ↔
      c.2 ≠ gen s.base c.1 ∧ outputLabel c.1 w = s.base.U c.1 := by
  by_cases h : c.2 = gen s.base c.1
  · simp only [deepQuote, if_pos h, ne_eq, not_true_eq_false, false_and]
    split_ifs <;> simp [Action.bid, Action.projected]
  simp only [deepQuote, if_neg h, ne_eq, h, not_false_eq_true, true_and, outputLabel]
  split_ifs <;> simp only [Action.bid, Action.projected, Option.some.injEq] <;>
    exact ⟨fun e => Fin.ext e.symm, fun e => (congrArg Fin.val e).symm⟩

theorem layer_charge (H : Short2755.Primary.RootGame.Alias29.External.Projection.DigTab)
    (o : Message → Lookup) (es : History sz) (c : DCell) :
    (s.deepQuote (es.map (annotate o)) c).bid.lowFee =
      if (miss (s.layer H o) es c).isSome then deepPrice c.1 else 0 := by
  rw [deep_charge]
  rfl

end
end Uniform2754.Compiler.Tape.ReaderService.SitePlan
