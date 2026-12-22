import Uniform2754IncompletePrefixUnitTotal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

namespace Backward

theorem tileWidth (m : ℕ) (z : Spot) (hz : z ∈ slotsHere 1 11) (hm : m ≤ z.1) :
    intervals.right z - intervals.left z ≤ size (11-m) := by
  have age := ((slotsMem z).mp hz).1
  have le : size (11-z.1) ≤ size (11-m) :=
    pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by omega)
  refine le_trans ?_ le
  rw [show 11-z.1 = 11-z.1-1+1 by omega,size_succ]
  simp only [intervals,Cover.L,Cover.R]
  have eq : (2*z.2+1)*size (11-z.1-1) - (2*z.2-1)*size (11-z.1-1) =
      2*size (11-z.1-1) := by ring
  omega

theorem tooFar (D : Cover.Band Spot) (m : ℕ) (p : ℚ) (f : Spot → ℚ)
    (g stop : ℤ) (hg : 0 ≤ g)
    (width : ∀ z ∈ slotsHere 1 11, m ≤ z.1 → D.right z - D.left z ≤ size (11-m))
    (n : ℕ) (l r : ℤ) (short : r + n*(g+size (11-m)) < stop) :
    sideReplay (D.side stop) (slotsHere 1 11) g stop (unitFee m p f) n l r = 0 := by
  induction n generalizing l r with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at short
    rw [sideReplay,if_neg (ne_of_lt short)]
  | succ n ih =>
    have pos := size_pos (11-m)
    have nn : 0 ≤ (n:ℤ)*(g+size (11-m)) := by positivity
    rw [Nat.cast_succ,add_mul,one_mul] at short
    rw [sideReplay,if_neg (by omega),zero_add]
    apply sum_eq_zero
    intro z hz
    by_cases eligible : m ≤ z.1
    · obtain ⟨mem,⟨_,le,_⟩,_⟩ := mem_filter.mp hz
      change D.left z ≤ r+g at le
      have span := width z mem eligible
      have rest := ih (r+g) (D.right z) (by omega)
      exact mul_eq_zero_of_right _ rest
    rw [unitFee,if_neg eligible,zero_mul]

#print axioms tileWidth
#print axioms tooFar
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
