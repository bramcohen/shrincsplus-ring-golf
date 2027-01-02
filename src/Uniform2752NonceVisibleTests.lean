import Uniform2752NonceVisiblePath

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

variable (C : I → Copy sz B n) (fib : B → FibTab)
    (bids : B → List (Entry sz) → Query → Bid)

def SignAt (b : B) (E : List (Entry sz)) (m : Message) (l : Lookup)
    (y : Option (Signature sz)) : Prop :=
  ∃ i es, (C i).Signs es m ∧ (C i).tag = b ∧ (C i).entries es = E ∧
    (C i).lookup m = l ∧ (C i).payload es m = y

def WordAt (b : B) (E : List (Entry sz)) (q : Query) (d y : Wd) : Prop :=
  frame q = none ∧ q ≠ padding ∧ ∃ i es, (C i).Fresh es q ∧
    (C i).tag = b ∧ (C i).entries es = E ∧ tapeAt (C i).tape es = d ∧
    (C i).answer es q = y

def PadAt (b : B) (y : Wd) : Prop :=
  ∃ i es, (C i).Fresh es padding ∧ (C i).tag = b ∧ (C i).answer es padding = y

structure Tests : Prop where
  signs : ∀ b E m l, UniqueAt (SignAt C b E m l)
  words : ∀ b E q, Compatible (WordAt C b E q)
  pads : ∀ b, UniqueAt (PadAt C b)
  frames : ∀ i es q l, (C i).Fresh es q → frame q = some l →
    fib (C i).tag (l,(C i).digest l) = (C i).answer es q

def Realizable : Prop :=
  ∃ p : B → Desk sz, (∀ b, (p b).selector = fib b) ∧ (∀ b, (p b).bid = bids b) ∧
    ∀ i, (C i).Matches (p (C i).tag)

theorem necessary (h : Realizable C fib bids) : Tests C fib := by
  obtain ⟨p,sel,_,ok⟩ := h
  constructor
  · intro b E m l
    apply (unique_iff _ none).mpr
    refine ⟨(p b).payload E m l, ?_⟩
    rintro y ⟨i,es,hit,rfl,rfl,rfl,rfl⟩
    exact ((C i).sign_eq _ es m).symm.trans ((ok i).sign es m hit)
  · intro b E q
    apply (compatible_iff _).mpr
    refine ⟨(p b).partialWord E q, ?_⟩
    rintro d y ⟨fr,np,i,es,hit,rfl,rfl,rfl,rfl⟩
    exact ((C i).word_eq _ es q fr np).symm.trans ((ok i).fresh es q hit)
  · intro b
    apply (unique_iff _ (0 : Wd)).mpr
    refine ⟨(p b).back, ?_⟩
    rintro y ⟨i,es,hit,rfl,rfl⟩
    exact ((C i).pad_eq _ es).symm.trans ((ok i).fresh es padding hit)
  · intro i es q l hit fr
    rw [← sel]
    exact ((C i).frame_eq _ es q fr).symm.trans ((ok i).fresh es q hit)

#print axioms necessary

end VisibleDesk
end
end Uniform2754.Compiler.Tape.ReaderService
