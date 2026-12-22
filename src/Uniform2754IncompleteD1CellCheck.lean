import Uniform2754IncompleteD1CellBudget
import Uniform2754IncompleteD1Empty
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1
set_option exponentiation.threshold 4096

def multiplier (i : Fin 28) (k : Fin 3) : ℚ≥0 :=
  ⟨Load.commonPrice k i * (Load.unitCap k * 2) * 10^6,
    mul_nonneg (mul_nonneg (by unfold Load.commonPrice Load.common; positivity)
      (mul_nonneg (Load.capPos k) (by norm_num))) (by norm_num)⟩

structure CellCheck (book : hasPrices) (i : Fin 28) (j : Fin 44) (k : Fin 3) where
  schedule : Schedule
  momentsWord : ℕ
  termsWord : ℕ
  areaWord : ℕ
  forest : _root_.Uniform2754.D1.Packed.Inputs (moments j k i) (multiplier i k * 2^192) (i.val+1)
    (fun c => (atCell book schedule i j k).byCount (moments j k i) c * 2^252)
    i.val momentsWord termsWord
  area : (atCell book schedule i j k).areaTotal (moments j k i) *
    multiplier i k * 2^444 ≤ areaWord
  fits : (_root_.Uniform2754.D1.Packed.loop i.val momentsWord termsWord _root_.Uniform2754.D1.Packed.zero + areaWord) *
    10^8 ≤ _root_.Uniform2754.D1.cells i j k * 2^444

private theorem unscale (i : Fin 28) (k : Fin 3) (z : ℚ≥0) (n : ℕ)
    (le : z * multiplier i k ≤ (n:ℚ≥0)/10^8) :
    Load.commonPrice k i * (Load.unitCap k * ((2*z:ℚ≥0):ℚ)) * 10^6 ≤ (n:ℚ)/10^8 := by
  have b := NNRat.coe_le_coe.mpr le
  push_cast at b ⊢
  refine le_trans (le_of_eq ?_) b
  change _ = (z:ℚ) * (Load.commonPrice k i * (Load.unitCap k * 2) * 10^6)
  ring

theorem CellCheck.cover {book : hasPrices} {i : Fin 28} {j : Fin 44} {k : Fin 3}
    (x : CellCheck book i j k) : Covered book i j k := by
  refine ⟨x.schedule,?_⟩
  have bound := (atCell book x.schedule i j k).fits (moments j k i) (Nat.succ_pos _)
    (multiplier i k) x.forest x.area x.fits
  exact unscale i k _ _ bound

theorem checkedInvoice (book : hasPrices)
    (input : ∀ (i : Fin 28) (j : Fin 44) (k : Fin 3), inRange j → 4 ≤ i.val+1 →
      (i,j,k) ∉ emptyCases → Nonempty (CellCheck book i j k)) :
    totalCost gapRows ≤ 50813 / 100 := by
  apply invoice book
  intro i j k active lo
  by_cases h : (i,j,k) ∈ emptyCases
  · exact emptyCovered book (casesChecked (i,j,k) h)
  obtain ⟨x⟩ := input i j k active lo h
  exact x.cover

#print axioms checkedInvoice
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
