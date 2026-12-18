import Uniform2754OrdinaryHistoryProbePickNetLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H : Type} [Fintype H] [DecidableEq H]
open Assignment PhysicalSum
namespace BatchData
variable (d : Fin 4)

open Wide.History2754.Witness.Discount (Selection)
open Wide.History2754.Draws
variable (Q z : ℕ) (m : Paired.Mask) (s : Selection)

open Signed

variable {D : Type} [Fintype D] [DecidableEq D] (root : (D ↪ H) → Option H)
    (score : (D ↪ H) → H → ℕ) (early late : Chart)


variable (u : ℕ) (g : H → Status) (r : H → Choice) (b : H → Run)

theorem minOrder (y : Named D early.D late.D r b) :
    ∃ i : bookings g r b,∀ j,numericFee d root score early late u g y i ≤
      numericFee d root score early late u g y j := by
  obtain ⟨i,_,h⟩ := exists_min_image univ (numericFee d root score early late u g y)
    ⟨Equiv.refl _,mem_univ _⟩
  exact ⟨i,fun j => h j (mem_univ _)⟩

def best :=
  ∑ y,numericFee d root score early late u g y
    (Classical.choose (minOrder d root score early late u g r b y))

theorem bestIff (value : ℚ) :
    numericBound d root score early late u g r b value ↔
    best d root score early late u g r b ≤ value := by
  constructor
  · rintro ⟨sort,limit⟩
    exact le_trans (sum_le_sum fun y _ =>
      Classical.choose_spec (minOrder d root score early late u g r b y) (sort y)) limit
  intro h
  exact ⟨fun y => Classical.choose (minOrder d root score early late u g r b y),h⟩

#print axioms bestIff
end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
