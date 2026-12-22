import Uniform2754LightStockPrices

/-! UNTESTED. Only the arrival and cap checks vary once the matrix stock has been certified. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad


structure StockCaps (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T : Arrivals) (i : Fin 3)
    (S : ℕ → FitMenu.MatrixSupply) : Prop where
  reduced : ∀ b, 1 ≤ b → b ≤ 2 → ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
    FitMenu.limitedArrivalTile (Event.width i) b (t.val+1) (FitMenu.tailLimit b) (T i b) k x = true
  full : ∀ b, 3 ≤ b → b ≤ 6 → ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
    FitMenu.arrivalTile (Event.width i) b (t.val+1) (T i b) k x = true
  last : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, FitMenu.capTile (t.val+1) (4000 * 2^144)
    (F.base i 0) (fun h w => F.last h w * H (t.val+1)) (tags i 0) k x = true
  next : ∀ m < 4, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
    FitMenu.pairedCapTile (Event.width i) (7-(m+1)) (t.val+1) (F.base i (m+1))
      (T i (7-(m+1))) (F.stockContinuation t tags slots i S (7-(m+1))) (tags i (m+1)) k x = true
  tail : FitMenu.pairedTail (Event.width i) (t.val+1) (F.base i 5)
    (T i 2) (F.stockContinuation t tags slots i S 2) (slots i) (extra i) = true
  root : FitMenu.pairedRootCaps (Event.width i) (t.val+1) (F.base i 6)
    (T i 1) (F.stockContinuation t tags slots i S 1) (hits i) = true

theorem StockCaps.invoice {F : FittedLoad} {t : Fin 28} {tags : Tags}
    {slots extra hits : Fin 3 → ℕ → ℕ} {T : Arrivals} {i : Fin 3}
    {S : ℕ → FitMenu.MatrixSupply} {q : ℕ}
    (checks : F.StockCaps t tags slots extra hits T i S)
    (ok : F.MatrixStock q i S) (size : t.val+1 ≤ q) :
    F.PairedInvoice t tags slots extra hits T i (F.stockContinuation t tags slots i S) := by
  obtain ⟨prices, root⟩ := ok.prices t size tags slots
  exact ⟨checks.reduced, checks.full, checks.last, prices, checks.next,
    checks.tail, root, checks.root⟩

#print axioms StockCaps.invoice
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
