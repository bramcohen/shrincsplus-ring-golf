import Uniform2754LightPositiveSound

/-! UNTESTED. Each count pair checks the terminal cap and the four cached steps. The last two stages are separate from the count loop. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad


def stockCapTile (F : FittedLoad) (t : Fin 28) (tags : Tags) (slots : Fin 3 → ℕ → ℕ)
    (T : Arrivals) (i : Fin 3) (S : ℕ → FitMenu.MatrixSupply) (k x : ℕ) :=
  FitMenu.capTile (t.val+1) (4000 * 2^144) (F.base i 0)
    (fun h w => F.last h w * H (t.val+1)) (tags i 0) k x &&
  (List.range 4).all fun m =>
    FitMenu.pairedCapTile (Event.width i) (7-(m+1)) (t.val+1) (F.base i (m+1))
      (T i (7-(m+1))) (F.stockContinuation t tags slots i S (7-(m+1))) (tags i (m+1)) k x

def stockEnd (F : FittedLoad) (t : Fin 28) (tags : Tags) (slots extra hits : Fin 3 → ℕ → ℕ)
    (T : Arrivals) (i : Fin 3) (S : ℕ → FitMenu.MatrixSupply) :=
  FitMenu.pairedTail (Event.width i) (t.val+1) (F.base i 5)
      (T i 2) (F.stockContinuation t tags slots i S 2) (slots i) (extra i) &&
    FitMenu.pairedRootCaps (Event.width i) (t.val+1) (F.base i 6)
      (T i 1) (F.stockContinuation t tags slots i S 1) (hits i)

theorem TenStripes.caps {top : Fin 28} {T : Arrivals} (ok : TenStripes top T)
    (F : FittedLoad) (t : Fin 28) (size : t.val ≤ top.val) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (i : Fin 3) (S : ℕ → FitMenu.MatrixSupply)
    (tiles : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      F.stockCapTile t tags slots (sharedArrivals top t T) i S k x = true)
    (ends : F.stockEnd t tags slots extra hits (sharedArrivals top t T) i S = true) :
    F.StockCaps t tags slots extra hits (sharedArrivals top t T) i S := by
  obtain ⟨low, high⟩ := ok.tiles t size i
  simp only [stockCapTile, Bool.and_eq_true, List.all_eq_true, List.mem_range] at tiles
  rw [stockEnd, Bool.and_eq_true] at ends
  exact ⟨low, high, fun k hk x hx => (tiles k hk x hx).1,
    fun m hm k hk x hx => (tiles k hk x hx).2 m hm, ends.1, ends.2⟩

#print axioms TenStripes.caps
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
