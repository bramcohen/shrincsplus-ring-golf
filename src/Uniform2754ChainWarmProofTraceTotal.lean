import Uniform2754ChainWarmProofAfterFour
import Uniform2754ChainWarmProofTraceReduction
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
namespace PackedInvoice

def price (K : Fin 28 → Local) (i : Fin 28) : ℚ :=
  if i.val+1 ≤ 4 then 0
  else Forward.totalPrice i (Forward.Machine.endPrice (2^500) (2^192) i (K i))

def charge (K : Fin 28 → Local) :=
  37500834 / 10^9 + ∑ i, price K i

def reference (i : Fin 28) : ℚ :=
  if i.val+1 ≤ 4 then 0 else groupedCaps i

theorem tailSum : ∑ i,reference i = 931674604414/10^9 := by decide +kernel

theorem invoice [Fact _root_.Uniform2754.WarmReplay] (now : Current) {E : LossDeck} (due : Due guide E) (K : Fin 28 → Local) :
    (∑ i : Fin 26,retainedAt i) ≤ charge K + dutyPrice E + 123/1000 := by
  let delta := fun i => price K i - reference i
  have zero : ∀ i : Fin 28,i.val+1 ≤ 4 → delta i = 0 := by
    intro i hi
    simp only [delta,price,reference,if_pos hi,sub_zero]
  have rest : ∀ i : Fin 28,4 < i.val+1 → Tight.Witness (2^500) i (groupedCaps i+delta i) := by
    intro i hi
    refine ⟨Forward.Machine.guarded i (K i),?_⟩
    unfold delta reference price
    rw [if_neg (by omega),if_neg (by omega),add_comm (groupedCaps i),sub_add_cancel]
    exact Forward.Machine.reduced i (K i) (by positivity) (by positivity) (by omega)
  refine (afterFour now due delta zero rest).trans (le_of_eq ?_)
  unfold delta charge
  rw [sum_sub_distrib,tailSum]
  ring

theorem capped [Fact _root_.Uniform2754.WarmReplay] (now : Current) {E : LossDeck} (due : Due guide E)
    (K : Fin 28 → Local) {z : ℚ} (check : charge K ≤ z) :
    (∑ i : Fin 26,retainedAt i) ≤ z + dutyPrice E + 123/1000 :=
  (invoice now due K).trans (add_le_add (add_le_add check le_rfl) le_rfl)

#print axioms invoice
#print axioms capped
