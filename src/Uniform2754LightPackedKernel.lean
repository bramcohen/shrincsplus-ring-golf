import Uniform2754LightPairedPacked
import Uniform2754LightRootReadBridge

/-! UNTESTED. The root kernel tile read through the packed matrices. `Packed.read_all` extends
`Packed.read_eq` to every `(h, t)` with `t < 4` (the dead words `false 0` and `false 1` select zero and are
zero), and `kernelTile_root_packed` states `kernelTile u 0 p false false K k 0 0` with the packed reader of
any valid `Packed` (for instance `pairedPacked`, `kernelTile_root_paired`). No `sorry`. -/
namespace Uniform2754.LightRootRead

theorem Packed.read_all {P : Packed} (ok : P.Valid) (k s : Nat) (h : Bool) (t : Nat) (ht : t < 4) :
    P.read k s h t = rootRead k s h t := by
  by_cases live : h = true ∨ 2 ≤ t
  · exact Packed.read_eq ok k s h t ht live
  · have dead : h = false ∧ t < 2 := by
      constructor
      · cases h
        · rfl
        · exact absurd (Or.inl rfl) live
      · omega
    obtain ⟨hf, hl⟩ := dead
    subst hf
    rw [rootRead_false_low k s t hl]
    simp [Packed.read, Packed.select, hl, shiftRead_zero]

end Uniform2754.LightRootRead

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

open _root_.Uniform2754.LightRootRead (Packed rootRead)

theorem kernelTile_root_packed (u : ℕ) (p : Menu) (K : LaneTable) (k : ℕ) (P : Packed)
    (ok : P.Valid) :
    kernelTile u 0 p false false K k 0 0 = true ↔
      ∀ g < 6, ∀ d < 4, K k 0 0 g d =
        slotPart k (fun s h t => P.read k s h t.val * (p g 0 ^ s * p g 1 ^ (k-s))) g d := by
  rw [kernelTile_root_read]
  simp only [_root_.Uniform2754.LightRootRead.Packed.read_all ok k _ _ _ (Fin.is_lt _)]

theorem kernelTile_root_paired (u : ℕ) (p : Menu) (K : LaneTable) (k : ℕ) :
    kernelTile u 0 p false false K k 0 0 = true ↔
      ∀ g < 6, ∀ d < 4, K k 0 0 g d =
        slotPart k (fun s h t =>
          _root_.Uniform2754.LightRootRead.pairedPacked.read k s h t.val *
            (p g 0 ^ s * p g 1 ^ (k-s))) g d :=
  kernelTile_root_packed u p K k _ _root_.Uniform2754.LightRootRead.pairedPacked_valid

#print axioms kernelTile_root_packed
#print axioms kernelTile_root_paired
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
