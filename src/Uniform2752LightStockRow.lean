import Uniform2754LightStockCaps
import Uniform2752LightLaterSupplied

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightStockRow` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. The ticket tables are determined by the shared stock. A row supplies only the load-dependent source and cap checks, arrival tables and allocation. -/
set_option autoImplicit false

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

abbrev Stock := Fin 3 → ℕ → FitMenu.MatrixSupply

def stockWeights (F : FittedLoad) (t : Fin 28) (tags : FittedLoad.Tags)
    (slots extra : Fin 3 → ℕ → ℕ) (S : Stock) : FittedLoad.Arrivals :=
  fun i => F.stockTicket t tags slots extra i (S i)

structure StockRow (t : Fin 28) (cuts : Thresholds) (base : Fin 3 → ℕ → Menu)
    (first : Window → ℕ) (last : Bool → Window → ℕ) (tags : FittedLoad.Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T : FittedLoad.Arrivals) (S : Stock)
    (a : ℕ → Fin 3 → ℕ) (cap : ℕ) : Prop where
  flight : 19 ≤ t.val → Reuse.Check grid cuts t
  low : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, (packedAt cuts 0 base t).FirstChoice t first k x
  high : ∀ h, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ d,
    (packedAt cuts 0 base t).priceTile t d (fun F => F.last h) (last h) k x = true
  caps : ∀ i, (pricedLoad t cuts base first last).StockCaps t tags slots extra hits T i (S i)
  rows : ∀ b < 8, ∀ i,
    let F := pricedLoad t cuts base first last
    F.markedRowCheck t hits T (stockWeights F t tags slots extra S) b i (a b i) = true
  total : FittedLoad.markedAllocation a cap = true

theorem StockRow.supplied {t : Fin 28} {cuts : Thresholds} {base : Fin 3 → ℕ → Menu}
    {first : Window → ℕ} {last : Bool → Window → ℕ} {tags : FittedLoad.Tags}
    {slots extra hits : Fin 3 → ℕ → ℕ} {T : FittedLoad.Arrivals} {S : Stock}
    {a : ℕ → Fin 3 → ℕ} {cap q : ℕ}
    (row : StockRow t cuts base first last tags slots extra hits T S a cap)
    (stock : ∀ i, (pricedLoad t cuts base first last).MatrixStock q i (S i)) (size : t.val+1 ≤ q) :
    LaterSupplied t cuts base first last tags slots extra hits T
      (stockWeights (pricedLoad t cuts base first last) t tags slots extra S) a cap :=
  ⟨row.flight, row.low, row.high, fun i => ⟨_, (row.caps i).invoice (stock i) size⟩,
    fun i b lo hi => (stock i).ticket t size tags slots extra b lo hi (T i b), row.rows, row.total⟩

#print axioms StockRow.supplied
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
