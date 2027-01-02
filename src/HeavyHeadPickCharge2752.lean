import HeavyHeadPickBundle2752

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

namespace Menus
open Donor Donor.Codes BandSites
variable {X : Type} [Fintype X] [DecidableEq X]
namespace Book
open Contacts.RootElim
variable (B : Book X)

open Contacts.Sieve Contacts.Sieve.Large.Direct.Late
namespace Picks
variable (k : Fin 3) (r : Ticket) (J : Finset X) (x : X → Arc)
  (b : PairKey) (e : Pick b.1 b.2 ≃ ↥(B.footprint b))
variable (D : X → ℕ) (n : List Arc → ℕ) (fixed : List Arc → Finset X)
variable (lot : Lot B k r J x D)
variable (size : Uniform B J n fixed)
variable (real : ∀ i, Ledger.Physical (Event.path k r) B.layout.first (B.layout.atSite i))
  (edge : ∀ i j, B.edge i j = Destination.physicalEdge (B.layout.atSite i) (B.layout.atSite j))
  {R : ℚ} {p : X → ℚ} (up : B.Quoted p R)

theorem fee_three : Destination.fee B (Event.path k r) true = B.headDirect (view B k r) true := by
  funext i
  simp [Destination.fee,headInterior,View.interiorPart,Large.Direct.Guard.interiorCap,view]

include lot real edge up

theorem triple_heads (T : Finset (List Arc)) (sub : T ⊆ triples)
    (hs : ∀ b ∈ B.choices, b.1 ∈ T) (empty : ∀ b ∈ B.choices, b.2 = [])
    (budget : T.card * Model.falling R 2048 3 ≤ B.principal.H) :
    jointHeads B.principal (clipped p D) (Destination.fee B (Event.path k r) true) := by
  rw [fee_three]
  refine B.three_heads (three B k r J x D lot T sub hs empty) (numbered_all B k r J x D lot)
    up (view B k r) x ⟨fun i => Destination.allowed _ _ _ (real i),?_,?_⟩ budget
  · intro i j
    rw [edge]
    exact Destination.cap _ _ _ _ (real i) (real j)
  intro b hb
  obtain ⟨e,h,_⟩ := lot b hb
  exact direct_three B k r J x b e h (empty b hb) (sub (hs b hb))

theorem mixed_heads (grid : ((bundle B k r J x D n fixed lot size).assemble R).Grid) :
    jointHeads B.principal (clipped p D) (Destination.fee B (Event.path k r) false) :=
  Destination.mixed B (Event.path k r) real edge (bundle B k r J x D n fixed lot size)
    grid (numbered_all B k r J x D lot) up
end Picks

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Picks.fee_three
#print axioms MarkerTerms.Menus.Book.Picks.triple_heads
#print axioms MarkerTerms.Menus.Book.Picks.mixed_heads
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
