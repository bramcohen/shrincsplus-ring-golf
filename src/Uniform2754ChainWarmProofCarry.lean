import Uniform2754ChainWarmProofQ3
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Bulk
/-- A checked prefix with remaining loads allowed to have signed adjustments. -/
def Funded (q : ℕ) (price : ℚ) : Prop :=
  ∀ (now : Current) {E : LossDeck}, Due guide E →
    ∀ delta : Fin 28 → ℚ, (∀ i : Fin 28, i.val+1 ≤ q → delta i = 0) →
    (∀ i : Fin 28, q < i.val+1 → Tight.Witness (2^500) i (groupedCaps i + delta i)) →
    (∑ i : Fin 26,retainedAt i) ≤ price + (∑ i,delta i) + dutyPrice E + 123/1000

theorem fundedThree [Fact _root_.Uniform2754.WarmReplay] : Funded 3 (931674851055/10^9) :=
  fun now _ due delta zero ok => afterThree now due delta zero ok

theorem Funded.advance {q : Fin 28} {price new : ℚ}
    (old : Funded q.val price) (check : Tight.Witness (2^500) q new) :
    Funded (q.val+1) (price + (new-groupedCaps q)) := by
  intro now E due delta zero ok
  let inc := fun i : Fin 28 => if i=q then new-groupedCaps q else 0
  have sum : (∑ i, inc i) = new-groupedCaps q := by simp [inc]
  have bound := old now due (fun i => inc i + delta i)
    (by
      intro i hi
      have ne : i ≠ q := by intro e;subst i;omega
      simp only [inc,if_neg ne,zero i (by omega),add_zero])
    (by
      intro i hi
      by_cases e : i=q
      · subst i
        rw [zero q le_rfl,add_zero,show inc q = new-groupedCaps q from if_pos rfl,show groupedCaps q + (new-groupedCaps q) = new by ring]
        exact check
      · have z : i.val ≠ q.val := fun h => e (Fin.ext h)
        rw [show inc i = 0 from if_neg e,zero_add]
        exact ok i (by omega))
  rw [sum_add_distrib,sum,←add_assoc] at bound
  exact bound
#print axioms Funded.advance
