import Uniform2752ReaderEmpty

/-! Resolve the background at a frame and at the padding query.
The partial word rule can read only the background of the current
address, and these special addresses must take that background. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame FibTab DigTab)
open Outer.Joint.ExtMeterB.Seed
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
attribute [local irreducible] frame

structure Sheet (sz : Sizes) where
  bg : Query → BitVec 256
  selector : FibTab
  payload : List (Entry sz) → Message → Lookup → Option (Signature sz)
  word : List (Entry sz) → Query → BitVec 256 → Option (BitVec 256)
  bid : List (Entry sz) → Query → Bid

namespace Sheet
variable {sz : Sizes} (s : Sheet sz)

def desk : Desk sz where
  back := s.bg padding
  selector := s.selector
  payload := s.payload
  partialWord es r := s.word es r (s.bg r)
  bid := s.bid

variable (fr : Query → Option (Short2755.Primary.RootGame.Counter92.Salt × Message))

def backgroundFor (H : DigTab) (r : Query) :=
  match fr r with
  | some l => s.selector (l, H l)
  | none => s.bg r

def resolvedFor (H : DigTab) (o : Message → Lookup) : Schema sz Empty where
  grant _ _ _ := false
  sign es m _ := s.payload (es.map (annotate o)) m (o m)
  rule es r _ := s.word (es.map (annotate o)) r (s.backgroundFor fr H r)

def OnlyFor : Prop :=
  ∀ es r w, (fr r ≠ none ∨ r = padding) → s.word es r w = some w

theorem specializedFor (ok : s.OnlyFor fr) (H : DigTab) (o : Message → Lookup) :
    s.desk.panel.schemaFor fr H o = s.resolvedFor fr H o := by
  have sign : (s.desk.panel.schemaFor fr H o).sign = (s.resolvedFor fr H o).sign := by
    funext es m v
    exact s.desk.sign_history o es m v
  have word : (s.desk.panel.schemaFor fr H o).rule = (s.resolvedFor fr H o).rule := by
    funext es r v
    simp only [Panel.schemaFor, resolvedFor, backgroundFor]
    cases h : fr r with
    | some l =>
      rw [ok _ _ _ (Or.inl (by rw [h]; simp))]
      rfl
    | none =>
      by_cases pad : r = padding
      · subst r
        simp only [ok _ _ _ (Or.inr rfl)]
        rfl
      · simp only [if_neg pad]
        exact s.desk.answer_history o es r v
  exact congrArg₂ (fun sign rule => Schema.mk (fun _ _ _ => false) sign rule) sign word

abbrev background := s.backgroundFor frame
abbrev resolved := s.resolvedFor frame
abbrev BackgroundOnly := s.OnlyFor frame

theorem specialized (ok : s.BackgroundOnly) (H : DigTab) (o : Message → Lookup) :
    s.desk.panel.schemaAt H o = s.resolved H o :=
  s.specializedFor frame ok H o

end Sheet
end
end Uniform2754.Compiler.Tape.ReaderService
