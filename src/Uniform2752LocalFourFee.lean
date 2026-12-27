import Uniform2754OrdinaryHistoryProbePickBestOrder
import Uniform2754ChainRimOwners
import Uniform2754ChainRimWarmCore

/-! Statement and proofs; built by the lead before landing.

LocalFour sections 1 and 2: the second bound of the row estimate. A label j is idle when the
picks are nonempty, no assigned owner of `y` is j, and j is not hit by `back r b y`.
The fee `fee1` is `Warm.basicWeight v 1` on idle labels (v the status of j) and the installed
`unitFee` elsewhere; every other argument of `unitFee` is kept. `numericFee1` is `numericFee`
with `fee1` in place of `unitFee`, `best1` takes the least order for each assignment and sums,
and `best1Iff` says a choice of one order per assignment with sum at most `v` exists exactly when
`best1 ≤ v`. -/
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

/-- Nothing in the assignment touches the label. -/
def idleLabel (y : Named D early.D late.D r b) (j : H) : Prop :=
  (picks early late).Nonempty ∧ (∀ i, (y.1 i).val ≠ j) ∧ j ∉ univ.image (Assignment.back r b y)

/-- The second fee: the warm weight on idle labels, the installed fee elsewhere. -/
def fee1 (y : Named D early.D late.D r b) (j : H) (flag : Bool) : ℚ :=
  if idleLabel early late r b y j then
    Reentry.Partial.Warm.basicWeight (PhysicalSum.ChainRim.status g r b j) 1 flag
  else unitFee d root score early late y u g j flag

theorem fee1_idle (y : Named D early.D late.D r b) (j : H) (flag : Bool)
    (h : idleLabel early late r b y j) :
    fee1 d root score early late u g r b y j flag =
      Reentry.Partial.Warm.basicWeight (PhysicalSum.ChainRim.status g r b j) 1 flag := by
  simp only [fee1, if_pos h]

theorem fee1_busy (y : Named D early.D late.D r b) (j : H) (flag : Bool)
    (h : ¬ idleLabel early late r b y j) :
    fee1 d root score early late u g r b y j flag =
      unitFee d root score early late y u g j flag := by
  simp only [fee1, if_neg h]

def numericFee1 (y : Named D early.D late.D r b) (order : bookings g r b) :=
  let label (i : Fin (Fintype.card (darkLabels g r b))) :=
    ((Fintype.equivFin (darkLabels g r b)).symm (order i)).val
  mix (netList true (fun i => fee1 d root score early late u g r b y (label i)))
    (rateTable (Fintype.card {j : H // active g r b j})) 0

def numericBound1 (v : ℚ) :=
  ∃ sort : Named D early.D late.D r b → bookings g r b,
    ∑ y, numericFee1 d root score early late u g r b y (sort y) ≤ v

theorem minOrder1 (y : Named D early.D late.D r b) :
    ∃ i : bookings g r b, ∀ j, numericFee1 d root score early late u g r b y i ≤
      numericFee1 d root score early late u g r b y j := by
  obtain ⟨i,_,h⟩ := exists_min_image univ (numericFee1 d root score early late u g r b y)
    ⟨Equiv.refl _,mem_univ _⟩
  exact ⟨i,fun j => h j (mem_univ _)⟩

def best1 :=
  ∑ y, numericFee1 d root score early late u g r b y
    (Classical.choose (minOrder1 d root score early late u g r b y))

theorem best1Iff (value : ℚ) :
    numericBound1 d root score early late u g r b value ↔
    best1 d root score early late u g r b ≤ value := by
  constructor
  · rintro ⟨sort,limit⟩
    exact le_trans (sum_le_sum fun y _ =>
      Classical.choose_spec (minOrder1 d root score early late u g r b y) (sort y)) limit
  intro h
  exact ⟨fun y => Classical.choose (minOrder1 d root score early late u g r b y),h⟩

#print axioms fee1_idle
#print axioms fee1_busy
#print axioms best1Iff
end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
