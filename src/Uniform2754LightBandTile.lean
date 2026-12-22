import Uniform2754LightFieldSlice

/-! UNTESTED. A fixed first count selects just two groups. Each side visits its own width consecutive fields, skipping labels that the second count cannot carry. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def bandTile (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ)
    (width : ℕ) (key row : ℕ → ℕ) (k x : ℕ) :=
  let side := fun h =>
    let g := groupOf h k
    (List.range width).all fun j =>
      let n := width*g+j
      if x < tagMin (key n/16) then true
      else checkSlice q D p f g (key n) (row n) k x
  side false && side true

theorem field_of_bandTiles {q D : ℕ} {p : Menu} {f : Bool → Window → ℕ}
    {width : ℕ} {key row : ℕ → ℕ}
    (tiles : ∀ k ≤ q, ∀ x ≤ q-k, bandTile q D p f width key row k x = true)
    (n : ℕ) (hn : n < 6*width) :
    checkFieldCap q D p f (n/width) (key n) (row n) = true := by
  have pos : 0 < width := by omega
  have hg : n/width < 6 := (Nat.div_lt_iff_lt_mul pos).mpr hn
  rw [checkFieldCap_slices]
  intro k kl ku x xl xu
  obtain ⟨hk, group⟩ := (group_range q k (n/width) hg).mp ⟨kl, ku⟩
  have both := tiles k hk x xu
  simp only [bandTile, Bool.and_eq_true, List.all_eq_true, List.mem_range] at both
  have side (h : Bool) (eq : groupOf h k = n/width) :
      checkSlice q D p f (n/width) (key n) (row n) k x = true := by
    cases h
    · have step := both.1 (n%width) (Nat.mod_lt _ pos)
      rw [eq, Nat.div_add_mod, if_neg (by omega)] at step
      exact step
    · have step := both.2 (n%width) (Nat.mod_lt _ pos)
      rw [eq, Nat.div_add_mod, if_neg (by omega)] at step
      exact step
  exact side _ group

#print axioms field_of_bandTiles
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
