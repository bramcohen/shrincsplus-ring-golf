import Uniform2754IncompleteD1ShortChord
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

def trim : ℚ≥0 := 18446744073709551615 / 18446744073709551616

theorem trim_le : trim ≤ 1 := by
  apply NNRat.cast_le (K := ℚ) |>.mp
  norm_num [trim]

def Large (x : ℚ≥0) := x = 0 ∨ 1 ≤ x

theorem largeGrid {n : ℕ} (hn : 0 < n) {x : ℚ≥0} (hx : 1 ≤ x) :
    1 ≤ Terminal.grid.up n x := by
  apply le_of_pow_le_pow_left₀ hn.ne' zero_le
  rw [one_pow]
  exact hx.trans (Terminal.grid.sound n x hn)

private theorem previous {n s : ℕ} (hs : 2^64 ≤ s) {x : ℚ≥0}
    (p : ∃ i : ℕ, x ≤ ((i:ℚ≥0)/s)^n)
    (h : 1 ≤ (Nat.find p : ℚ≥0)/s) :
    (trim * ((Nat.find p : ℚ≥0)/s))^n ≤ x := by
  have sp : (0:ℚ≥0) < s := by exact_mod_cast (show 0 < s by omega)
  have hi := (le_div_iff₀ sp).mp h
  rw [one_mul] at hi
  have i : s ≤ Nat.find p := by exact_mod_cast hi
  have lo := Nat.find_min p (show Nat.find p - 1 < Nat.find p by omega)
  refine le_trans (pow_le_pow_left₀ zero_le ?_ n) (le_of_not_ge lo)
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ zero_le
  rw [← add_le_add_iff_right (1:ℚ≥0),←Nat.cast_one (R := ℚ≥0),←Nat.cast_add,
    Nat.sub_add_cancel (by omega)]
  apply NNRat.cast_le (K := ℚ) |>.mp
  have b : (18446744073709551616 : ℚ) ≤ Nat.find p := by
    exact_mod_cast (show 18446744073709551616 ≤ Nat.find p by omega)
  norm_num [trim]
  linarith only [b]

theorem trimRoot {n : ℕ} (hn : 0 < n) {x : ℚ≥0} (hx : Large x) :
    (trim * Terminal.grid.up n x)^n ≤ x := by
  rcases hx with h|h
  · rw [h,gridZero,mul_zero,zero_pow hn.ne']
  have b := largeGrid hn h
  simp only [Terminal.grid,RootGrid.roots,dif_pos hn] at b ⊢
  apply previous _ _ b
  unfold Terminal.tier
  split_ifs <;> decide

#print axioms trimRoot
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
