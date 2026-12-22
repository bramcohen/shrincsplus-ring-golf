import Uniform2754LightArrivalInvoice
import Uniform2754LightWindowTile

/-! UNTESTED. The table cap slices of `ArrivalInvoice.next` split into fixed `k,x` tiles through
`capTile`; `ArrivalInvoice.of_tiles` builds the certificate from tiled `next` checks. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FitMenu

def tableCapTile (u b q : ℕ) (base prev : Menu) (T : Window → ℕ → ℕ → ℕ) (row : ℕ → ℕ)
    (k x : ℕ) :=
  capTile q (1000 * advanceUnit u b q 1) base
    (fun h w => 999 * tablePass u b q prev h true w (T (firstZero w))) row k x

theorem tableCapSlice_of_tiles (u b q : ℕ) (base prev : Menu) (T : Window → ℕ → ℕ → ℕ)
    (row : ℕ → ℕ) (k : ℕ)
    (h : ∀ x, x ≤ q-k → tableCapTile u b q base prev T row k x = true) :
    tableCapSlice u b q base prev T row k = true :=
  capSlice_of_tiles _ _ _ _ _ _ h

end FitMenu

namespace FittedLoad

theorem ArrivalInvoice.of_tiles {F : FittedLoad} {t : Fin 28} {tags : Tags}
    {hits : Fin 3 → ℕ → ℕ} {T : Arrivals} {i : Fin 3}
    (tiles : ∀ b, 1 ≤ b → b ≤ 6 → ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      FitMenu.arrivalTile (Event.width i) b (t.val+1) (T i b) k x = true)
    (last : ∀ k ≤ t.val+1, FitMenu.capSlice (t.val+1) (4000 * 2^144) (F.base i 0)
      (fun h w => F.last h w * H (t.val+1)) (tags i 0) k = true)
    (next : ∀ m < 5, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      FitMenu.tableCapTile (Event.width i) (7-(m+1)) (t.val+1) (F.base i (m+1))
        (FitMenu.cached (F.base i) (tags i) m) (T i (7-(m+1))) (tags i (m+1)) k x = true)
    (root : FitMenu.tableRootCaps (Event.width i) (t.val+1) (F.base i 6)
      (FitMenu.cached (F.base i) (tags i) 5) (T i 1) (hits i) = true) :
    F.ArrivalInvoice t tags hits T i :=
  ⟨tiles, last, fun m hm k hk =>
    FitMenu.tableCapSlice_of_tiles _ _ _ _ _ _ _ k (next m hm k hk), root⟩

#print axioms ArrivalInvoice.of_tiles
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
