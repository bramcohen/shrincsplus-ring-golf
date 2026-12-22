import Uniform2754LightCapSlices

/-! UNTESTED. Tiles of a window slice with fixed first two coordinates `k` and `x`. A slice check is the
conjunction of its `x`-tiles, so each tile can be certified separately; `CapsThrough` follows from tiled
cap checks. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

def windowTile (q k x : ℕ) (P : Window → Bool) : Bool :=
  (List.range (q-k-x+1)).all fun y =>
  (List.range (q-k-x-y+1)).all fun z =>
  (List.range (tagRangeSize x)).all fun tx =>
  (List.range (tagRangeSize y)).all fun ty =>
  (List.range (tagRangeSize z)).all fun tz => P ⟨k, x, y, z, tx, ty, tz⟩

theorem windowSlice_of_tiles (q k : ℕ) (P : Window → Bool)
    (h : ∀ x, x ≤ q-k → windowTile q k x P = true) : windowSlice q k P = true := by
  unfold windowSlice
  rw [List.all_eq_true]
  intro x hx
  have := List.mem_range.mp hx
  exact h x (by omega)

theorem windowTiles_sound {q : ℕ} {P : Window → Bool}
    (tiles : ∀ k ≤ q, ∀ x, x ≤ q-k → windowTile q k x P = true) :
    ∀ w, domain q w → P w = true :=
  windowSlice_sound fun k hk => windowSlice_of_tiles q k P (tiles k hk)

namespace FitMenu

def capTile (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ) (row : ℕ → ℕ) (k x : ℕ) :=
  windowTile q k x fun w => withinCap q D p f row false w && withinCap q D p f row true w

theorem capSlice_of_tiles (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ) (row : ℕ → ℕ) (k : ℕ)
    (h : ∀ x, x ≤ q-k → capTile q D p f row k x = true) : capSlice q D p f row k = true :=
  windowSlice_of_tiles q k _ h

theorem CapsThrough.of_tiles {u q : ℕ} {base : ℕ → Menu} {L : Bool → Window → ℕ}
    {tags : ℕ → ℕ → ℕ} {stop : ℕ}
    (last : ∀ k ≤ q, ∀ x, x ≤ q-k → capTile q (4000 * 2^144) (base 0)
      (fun h w => L h w * H q) (tags 0) k x = true)
    (next : ∀ m < stop, ∀ k ≤ q, ∀ x, x ≤ q-k →
      capTile q (1000 * advanceUnit u (7-(m+1)) q 1) (base (m+1))
        (fun h w => 999 * sparsePass u (7-(m+1)) q (cached base tags m) h true w)
        (tags (m+1)) k x = true) :
    CapsThrough u q base L tags stop :=
  ⟨fun k hk => capSlice_of_tiles _ _ _ _ _ _ (last k hk),
   fun m hm k hk => capSlice_of_tiles _ _ _ _ _ _ (next m hm k hk)⟩

#print axioms windowSlice_of_tiles
#print axioms windowTiles_sound
#print axioms CapsThrough.of_tiles
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
