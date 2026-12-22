import Uniform2754LightRootRead
import Uniform2754LightRootWord

/-! UNTESTED. Bridge from the Init-only shift reader of `LightRootRead` to `rootWord`. `shiftRead_eq_unpack`
turns a shift and mask into `unpack`, `rootWord_eq_read` identifies `rootWord k s h t` with `rootRead k s h t.val`
for every `Fin 4` entry, `rootWord_live` with `liveRead` (so only the six live words are read), and
`kernelTile_root_read` restates `kernelTile_root` with the Init-only reader. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

open Paired.RapidRank
open _root_.Uniform2754.LightRootRead (shiftRead rootRead liveRead liveRead_eq)

theorem shiftRead_eq_unpack (bits z r : ℕ) :
    shiftRead bits z r = _root_.Alias29.Radix.unpack (2^bits) z r := by
  simp only [shiftRead, Nat.shiftRight_eq_div_pow, pow_mul]
  induction r generalizing z with
  | zero => simp [_root_.Alias29.Radix.unpack]
  | succ r ih =>
    rw [_root_.Alias29.Radix.unpack, ← ih, Nat.div_div_eq_div_mul, pow_succ']

theorem rootWord_eq_read (k s : ℕ) (h : Bool) (t : Fin 4) :
    rootWord k s h t = rootRead k s h t.val := by
  simp only [rootWord, rootRead, _root_.Uniform2754.LightRootRead.rootMatrix, shiftRead_eq_unpack]

theorem rootWord_live (k s : ℕ) (h : Bool) (t : Fin 4) :
    rootWord k s h t = liveRead k s h t.val := by
  rw [rootWord_eq_read, liveRead_eq]

theorem kernelTile_root_read (u : ℕ) (p : Menu) (K : LaneTable) (k : ℕ) :
    kernelTile u 0 p false false K k 0 0 = true ↔
      ∀ g < 6, ∀ d < 4, K k 0 0 g d =
        slotPart k (fun s h t => rootRead k s h t.val * (p g 0 ^ s * p g 1 ^ (k-s))) g d := by
  rw [kernelTile_root]
  simp only [rootWord_eq_read]

#print axioms shiftRead_eq_unpack
#print axioms rootWord_eq_read
#print axioms rootWord_live
#print axioms kernelTile_root_read
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
