import Uniform2754ChainWarmProofFour
import Uniform2754ChainWarmProofMenuPack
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

namespace FourPool

open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu
namespace Tabulated

def test (l : ℕ) (m : Mask) : Prop :=
  ∀ e : Fin 5,
    let y := BatchMenu.back e.val 4 l m false
    y e.val 1 < BatchMenu.radix e.val ∧
      ∀ s : Fin 3, ∀ j : Fin 5, s.val ≤ e.val → j.val ≤ e.val →
        pull y e.val s.val j.val ≤ upG m.card s.val e.val j.val

theorem covered (l : ℕ) (m : Mask) (ok : test l m) : Rear l m := by
  intro s e j hs hj
  unfold backRow
  rw [if_neg (by omega)]
  rw [backRead 4 l m false e.val s.val j.val hs hj (ok e).1]
  exact (ok e).2 s j hs hj

theorem lifted15At0 : Rear 0 (masked 15) := by
  apply covered
  have z : masked 15 = ({0,1,2,3} : Mask) := by decide +kernel
  rw [z]
  simp [test,BatchMenu.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
#print axioms lifted15At0
