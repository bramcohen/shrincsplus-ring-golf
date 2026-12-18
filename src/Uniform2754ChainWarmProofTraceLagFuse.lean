import Uniform2754ChainWarmProofTraceLagJoin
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

namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Sleep
open WarmCore.Intake (Occupancy)
open WarmCore.Intake.Light
open Send.Sleep
variable {i : Fin 28}

/-- A common integral scale lets all widths share exactly one state table. -/
structure WidthBasis (i : Fin 28) where
  units : Fin 3 → ℕ
  rate : ℚ
  nn : 0 ≤ rate
  exactRate : ∀ a, RoundedRates.weight i a = rate * units a

def unified (T : Frames i) (B : WidthBasis i) : Occupancy :=
  fun k f g c F G C =>
    B.units 0 * (T 0).values k f g c F G C +
    B.units 1 * (T 1).values k f g c F G C +
    B.units 2 * (T 2).values k f g c F G C

theorem unifiedMass (T : Frames i) (B : WidthBasis i) (s : Marked) :
    keptMass T s = B.rate / ((2^192:ℕ):ℚ) * Inverse.weight (unified T B) s := by
  unfold keptMass
  rw [Fin.sum_univ_three]
  simp only [B.exactRate,Inverse.weight,unified,Nat.cast_add,Nat.cast_mul]
  ring

theorem unifiedBill (T : Frames i) (B : WidthBasis i) (f : Marked → ℚ) (hf : ∀ s,0 ≤ f s) :
    ∑ s ∈ live T,keptMass T s * f s ≤ B.rate / ((2^192:ℕ):ℚ) *
      bill (Lag.records (i.val+1) (unified T B)) f := by
  have h : ∀ s ∈ live T,0 < Inverse.weight (unified T B) s →
      (asPoint s,Inverse.weight (unified T B) s) ∈ Lag.records (i.val+1) (unified T B) :=
    fun s hs => recorded _ _ s ((memUniverse s _).mp (mem_filter.mp hs).1)
  apply le_trans _ (mul_le_mul_of_nonneg_left (billBound _ _ hf _ _ h)
    (div_nonneg B.nn (by positivity)))
  rw [mul_sum]
  exact sum_le_sum (fun s _ => by rw [unifiedMass T B,mul_assoc])

def condensed (T : Frames i) (B : WidthBasis i) (d : Fin 4) (count : ℕ) (m : Mask) (p : ℕ)
    (k : LagKey) :=
  B.rate / ((2^192:ℕ):ℚ) * (turnRate p *
    (Lag.cost Bulk.Capped.grid.m (i.val+1) d.val (maskSlot m).val count p k.1 k.2.1 k.2.2.1 k.2.2.2
      (Lag.records (i.val+1) (unified T B)):ℚ))

theorem condensedBound (T : Frames i) (B : WidthBasis i) (d : Fin 4) (count lim : ℕ)
    (m : Mask) (p : ℕ) (k : LagKey) (hm : m ∈ Bands.first d)
    (hk : allowedLag (i.val+1) 26 count lim p k) :
    foldedWeight T d count lim m p k ≤ condensed T B d count m p k := by
  apply (unifiedBill T B (indexed (i.val+1) d count lim m p k) (indexedNN _ _ _ _ _ _ _)).trans
  rw [rawBill _ _ _ _ _ _ _ _ hm hk]
  exact le_rfl

#print axioms condensedBound
