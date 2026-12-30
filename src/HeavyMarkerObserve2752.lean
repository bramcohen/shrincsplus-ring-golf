import HeavyMarkerVolume2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open Target.Owners Meeting.Projection GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (l : Timeline) (f : Setting) (b : Fin 11 → Read.Word)

abbrev Starts := ∀ z, Lane (l z) (f z) → Fin 5

variable (k : Fin 3) (a : Fin q → Tape k)

def view (o : Labels l f q) (t : Starts l f) (p : Rest k q) : History l f :=
  fun z => (p.1 z (.inl ()),fun u => (t z u,p.1 z (.inr (o z u)),
    Meeting.bits (direction k (a (o z u))) (4*z.val)))

theorem view_ranks (o : Labels l f q) (t : Starts l f) (p : Rest k q) :
    ranks l f (view l f k a o t p) = selectRanks (namesAt l f o) p.1 := by
  funext z i
  cases i <;> rfl

def Compatible (o : Labels l f q) (t : Starts l f) (Q : Rest k q → Prop) (y : History l f) :=
  ∃ p, Q p ∧ tracks l f b (view l f k a o t p) y

theorem order_le (o : Labels l f q) (t : Starts l f) (Q : Rest k q → Prop) :
    (avg fun p => if Q p then (1:ℚ) else 0) ≤
      (∑ y, if Compatible l f b k a o t Q y then share l f b y else 0) / rankSize l f := by
  apply residual_le l f b k o
  exact fun p h => ⟨view l f k a o t p,view_ranks l f k a o t p,fun _ ok => ⟨p,h,ok⟩⟩

end MarkerTerms

#print axioms MarkerTerms.view_ranks
#print axioms MarkerTerms.order_le
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
