import Uniform2752ReaderEmpty

/-! NonceVisibleDesk2752. -/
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

open Channel Channel.Live
namespace VisibleDesk
variable {sz : Sizes} {B I : Type} {n : ℕ}

def UniqueAt {A : Type} (p : A → Prop) : Prop :=
  ∀ x y, p x → p y → x = y

theorem unique_iff {A : Type} (p : A → Prop) (fallback : A) :
    UniqueAt p ↔ ∃ z, ∀ x, p x → z = x := by
  constructor
  · intro h
    by_cases ex : ∃ x, p x
    · obtain ⟨x,hx⟩ := ex
      exact ⟨x,fun y hy => h x y hx hy⟩
    · exact ⟨fallback,fun x hx => (ex ⟨x,hx⟩).elim⟩
  · rintro ⟨z,h⟩ x y hx hy
    exact (h x hx).symm.trans (h y hy)

abbrev Wd := BitVec 256

def Compatible (p : Wd → Wd → Prop) : Prop :=
  UniqueAt (fun y => ∃ d, p d y) ∨ ∀ d y, p d y → d = y

theorem compatible_iff (p : Wd → Wd → Prop) :
    Compatible p ↔ ∃ a : Option Wd, ∀ d y, p d y → a.getD d = y := by
  constructor
  · rintro (h | h)
    · obtain ⟨w,hw⟩ := (unique_iff _ (0 : Wd)).mp h
      exact ⟨some w,fun d y hy => hw y ⟨d,hy⟩⟩
    · exact ⟨none,h⟩
  · rintro ⟨a,h⟩
    cases a with
    | none => exact Or.inr h
    | some w =>
      left
      rintro x y ⟨d,hd⟩ ⟨e,he⟩
      exact (show w = x from h d x hd).symm.trans (h e y he)

#print axioms unique_iff
#print axioms compatible_iff

end VisibleDesk
end
end Uniform2754.Compiler.Tape.ReaderService
