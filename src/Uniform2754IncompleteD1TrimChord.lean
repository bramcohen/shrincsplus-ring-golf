import Uniform2754IncompleteD1RootSlack
import Uniform2754IncompleteChords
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

theorem Large.pow {x : ℚ≥0} (hx : Large x) (e : ℕ) : Large (x^e) := by
  rcases hx with h|h
  · cases e <;> simp [Large,h]
  exact Or.inr (one_le_pow₀ h)

theorem Large.mul {x y : ℚ≥0} (hx : Large x) (hy : Large y) : Large (x*y) := by
  rcases hx with h|h
  · exact Or.inl (by rw [h,zero_mul])
  rcases hy with g|g
  · exact Or.inl (by rw [g,mul_zero])
  exact Or.inr (one_le_mul_of_one_le_of_one_le h g)

theorem trimChord {ι : Type} (s : Finset ι) (r : ℕ) (z : ι → ℕ → ℚ≥0)
    (hz : ∀ i ∈ s, ∀ e, Large (z i e)) :
    trim * ∑ i ∈ s, chord Terminal.grid r (z i) ≤
      chord Terminal.grid r (fun e => ∑ i ∈ s, z i e) := by
  have small (x : ℚ≥0) : trim*x ≤ x := mul_le_of_le_one_left zero_le trim_le
  by_cases h : r = 0
  · simp only [chord,if_pos h]
    exact small _
  by_cases u : r = 1
  · simp [chord,u]
  have step (lo hi n d : ℕ) (lt : n < d) :
      trim * ∑ i ∈ s, (if n = 0 then z i lo else
        Terminal.grid.up d (z i lo ^ (d-n) * z i hi ^ n)) ≤
      if n = 0 then ∑ i ∈ s, z i lo else
        Terminal.grid.up d ((∑ i ∈ s, z i lo) ^ (d-n) * (∑ i ∈ s, z i hi) ^ n) := by
    rw [mul_sum]
    refine interpolate s Terminal.grid _ (fun i => z i lo) (fun i => z i hi) lt ?_ le_rfl le_rfl
    intro i hi'
    split
    · rename_i hn
      subst n
      simpa using pow_le_pow_left₀ zero_le (small (z i lo)) d
    exact trimRoot (by omega) (((hz i hi' lo).pow _).mul ((hz i hi' hi).pow _))
  simp only [chord,if_neg h,if_neg u]
  apply step
  split_ifs <;> norm_num <;> omega

#print axioms trimChord
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
