import Uniform2754LightStockRow
import Uniform2754LightInvoiceStripes
import Uniform2754LightSupplyTest

/-! UNTESTED. The source and tag data do not enter these checks. Apply the same positivity floor to the raw menu as pricedLoad. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad

open _root_.Uniform2754.LightMatrixBank
open Paired.RapidRank

structure StockTests (q : ℕ) (base : Fin 3 → ℕ → Menu) (S : Stock)
    (headBank : Fin 3 → Bank) (rest : Bank) : Prop where
  heads : ∀ i, ∀ n ≤ q, stripe (headBank i) (widthAt (kindAt (Event.width i) 1)) 1 n = true
  common : ∀ n ≤ q, stripe rest 16 2 n = true
  tables : ∀ i, ∀ b, 1 ≤ b → b ≤ 6 → ∀ k ≤ q, ∀ n ≤ q-k, ∀ e ≤ n,
    FitMenu.supplyTest (FitMenu.invoiceBank headBank rest i b)
      (fun g j => max 1 (base i (6-b) g j)) (S i b) k n e = true

theorem StockTests.valid {q : ℕ} {base : Fin 3 → ℕ → Menu} {S : Stock}
    {headBank : Fin 3 → Bank} {rest : Bank}
    (ok : StockTests q base S headBank rest) (t : Fin 28) (cuts : Thresholds)
    (first : Window → ℕ) (last : Bool → Window → ℕ) (i : Fin 3) :
    (pricedLoad t cuts base first last).MatrixStock q i (S i) := by
  intro b lo hi
  have matrix := FitMenu.invoice_of_stripes Event.width headBank rest q ok.heads ok.common
    i b q lo (by omega) le_rfl
  exact FitMenu.MatrixSupply.of_test (S i b) matrix (ok.tables i b lo hi)

#print axioms StockTests.valid
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
