import Uniform2752InteriorJointRunPins

/-! JointTermImage2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Contacts.Cover Contacts.Sieve.Large PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
variable {k : Fin 3} {q : ℕ}
variable (k : Fin 3) (lo : 4 ≤ q) (hi : q ≤ 28) (menu : Finset Arc → ℕ)
  (c : Case) (u : Trace11) (z : Finset (Fin q) × Offsets)
  (t : Columns (finalState u).2.2.1.val z.2)
local notation "S" => fromTickets k q lo hi menu
local notation "Idx" => (RosterFor q u z.2 × TermIndex q)

def termPiece (a : Bucket q) (r : Ticket) (j : Idx) :=
  if forcedDraw S c u z t j.1 a r = 0 then (0:ℚ) else
    orderedTerm S (putCols k j.1 (a,r) (Sum.elim t.2.1 t.2.2,t.1)) a r j.2

local notation "piece" => termPiece k lo hi menu c u z t

theorem pieceTotal (a : Bucket q) (r : Ticket) :
    (∀ j, 0 ≤ piece a r j) ∧ ∑ j, piece a r j = ∑ f, forcedDraw S c u z t f a r := by
  constructor
  · intro j
    exact (forcedTerms (k := k) lo hi menu c u z t j.1 a r).1 j.2
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun f _ => (forcedTerms (k := k) lo hi menu c u z t f a r).2

theorem pieceCenters (a : Bucket q) (r : Ticket) (j : Idx) (nz : piece a r j ≠ 0) :
    List.ofFn (fun i => j.1 (.inl i)) = (centersAt k a r 44).toList := by
  let tag : Pins (Fin (finalState u).2.2.1.val ⊕ Fin z.2.1.val) :=
    (Sum.elim t.2.1 t.2.2,t.1)
  let Y := putCols k j.1 (a,r) tag
  have ok : fixedDraw S c u z t j.1 Y.1 Y.2 ≠ 0 :=
    fun eq => nz (if_pos eq)
  rw [fixedProjected,rosterBill] at ok
  split at ok
  · rename_i e
    obtain ⟨b,hb,_⟩ := e.2
    rw [← centerPins k j.1 a r tag 44 le_rfl]
    exact hb.2.2.1
  · exact (ok rfl).elim

theorem pieceInj (a : Bucket q) (r : Ticket) (i j : Idx)
    (x : piece a r i ≠ 0) (y : piece a r j ≠ 0)
    (terms : i.2 = j.2) (guards : ∀ v, i.1 (.inr v) = j.1 (.inr v)) : i = j := by
  apply Prod.ext _ terms
  exact recordsUnique
    ⟨pieceCenters k lo hi menu c u z t a r i x,rfl⟩
    ⟨pieceCenters k lo hi menu c u z t a r j y,congrArg List.ofFn (funext guards).symm⟩

#print axioms pieceTotal
#print axioms pieceCenters
#print axioms pieceInj
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
