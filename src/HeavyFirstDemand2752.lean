import HeavySlotBracket2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff

attribute [local irreducible] Finset.univ
set_option maxRecDepth 18000

namespace FirstSource
open Contacts.Sieve Contacts.Sieve.Large Contacts.Sieve.Small FirstCover
open Histories.MarkerTerms

-- Worker 2, Uniform2752LargeFirstPlan at 7ffe19d081, requiredCells.
def demand (q : ℕ) (xs : List Arc) :=
  let R := (gaps xs.toFinset).card
  let C := FirstBooks.C q
  (if xs.length ≤ 5 ∧ R ≤ 144 then windowDemand C xs.toFinset else R - C 2 / 4)
    - 4 * eta (gaps xs.toFinset)

theorem allowed_demand (q : ℕ) (xs : List Arc) :
    demand q xs ≤ windowDemand (FirstBooks.C q) xs.toFinset - 4 * eta (gaps xs.toFinset) := by
  unfold demand
  apply Nat.sub_le_sub_right
  split
  · exact le_rfl
  have two := le_sup (s := Icc 2 6) (f := fun h : ℕ =>
    ((resid h (gaps xs.toFinset)).card - FirstBooks.C q h + (2^h-1)) / 2^h)
    (show (2:ℕ) ∈ Icc 2 6 by decide)
  rw [Contacts.Sieve.resid_two _ (fun _ hz => mem_Ico.mp (mem_filter.mp hz).1)] at two
  refine le_trans ?_ two
  norm_num <;> omega

def family (b : Bool) := (arcs.powerset.image ordered).filter fun xs =>
  Enumerated xs ∧ decide (xs ∈ triples) = b

theorem member (xs : List Arc) (b : Bool) :
    xs ∈ family b ↔ Enumerated xs ∧ decide (xs ∈ triples) = b := by
  rw [family,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  exact mem_image.mpr ⟨xs.toFinset,mem_powerset.mpr (Menus.Book.PrivateCell.sub xs h.1),
    Menus.Book.PrivateCell.canonical xs h.1⟩

#print axioms allowed_demand
#print axioms member
end FirstSource
end WordTariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
