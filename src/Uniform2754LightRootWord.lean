import Uniform2754LightKernelTile
import Uniform2754LightBroadMatrix
import Uniform2754LightModeQuote

/-! UNTESTED. The root kernel tile `kernelTile u 0 base false false K k 0 0` at zero arrivals. For `b = 0`
the arrival kind is the first one (width 16, block 0), so the sliced word does not depend on `u`: it is the
light narrow matrix `modeMatrixN 16 0 0 0` read at `k` and `s` (`slicedWord_root`, `rootWord`).
`kernelTile_root` states the tile as the 24 explicit root matrix entries (`g < 6`, `d < 4`) against
`slotPart` of `rootWord`, and `rootWord_false_low` shows the unpaid word vanishes for tags below two.
No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

open Paired.RapidRank

def rootWord (k s : ℕ) (h : Bool) (t : Fin 4) : ℕ :=
  _root_.Alias29.Radix.unpack (2^512) (_root_.Alias29.Radix.unpack (2^14848)
    (_root_.Uniform2754.LightMode.modeMatrixN 16 0 0 0 (2^512) (2^14848) 28 false false h t.val) k) s

theorem slicedWord_root (u k s : ℕ) (h : Bool) (t : Fin 4) :
    slicedWord 5 u 0 k 0 0 s false false h t = rootWord k s h t := by
  have ka : kindAt u 0 = 0 := by simp [kindAt]
  rw [slicedWord_light, if_pos (by omega)]
  simp [rootWord, ka, widthAt, blockAt]

theorem kernelTile_root (u : ℕ) (p : Menu) (K : LaneTable) (k : ℕ) :
    kernelTile u 0 p false false K k 0 0 = true ↔
      ∀ g < 6, ∀ d < 4, K k 0 0 g d =
        slotPart k (fun s h t => rootWord k s h t * (p g 0 ^ s * p g 1 ^ (k-s))) g d := by
  rw [kernelTile_iff]
  simp only [laneKernel, Nat.add_zero, Nat.sub_self, slicedWord_root]

theorem unpack_zero_eq (R k : ℕ) : _root_.Alias29.Radix.unpack R 0 k = 0 := by
  induction k with
  | zero => simp [_root_.Alias29.Radix.unpack]
  | succ k ih => simpa [_root_.Alias29.Radix.unpack] using ih

theorem rootWord_false_low (k s : ℕ) (t : Fin 4) (ht : t.val < 2) :
    rootWord k s false t = 0 := by
  unfold rootWord
  rw [_root_.Uniform2754.LightMode.modeMatrixN_low (ht := ht)]
  simp [_root_.Uniform2754.LightMode.modeQuoteN, unpack_zero_eq]

#print axioms slicedWord_root
#print axioms kernelTile_root
#print axioms unpack_zero_eq
#print axioms rootWord_false_low
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
