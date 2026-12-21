import Uniform2754IncompleteSeedBits
import Uniform2754IncompleteSeedZeta
import Uniform2754IncompleteSeedScale
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
open Finset Contacts Terminal Reentry.Partial
open _root_.Uniform2754.IncompleteEndFold
open _root_.Alias29.FastEnd (layouts ways)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
open _root_.Uniform2754.IncompleteLaw (spec32)

open _root_.Uniform2754.IncompleteWordZeta _root_.Uniform2754.IncompleteWord
open Polynomial

def unitFresh (p : ℕ → ℚ≥0) := freshLaw p (fun _ => 1) 0 false

def weighted (w S k n i : ℕ) : ℚ≥0 :=
  let p := spec32.comp w
  (C (spec32.fee w) * lawPoly (live p 0) S ^ k * lawPoly (unitFresh p) S ^ n).coeff i

theorem scaled_mass (S : ℕ) (hS : S < 16) (k n i : ℕ) :
    scaled (bits S) k n i = ∑ w ∈ range spec32.count, (weighted w S k n i : ℚ) := by
  unfold scaled required table tableOf
  have distribute (P : Prop) [Decidable P] (f : ℕ → ℚ) :
      (if P then ∑ w ∈ range spec32.count, f w else 0) =
      ∑ w ∈ range spec32.count, if P then f w else 0 := by
    by_cases h : P <;> simp [h]
  simp only [NNRat.cast_sum,distribute]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro w _
  let p := spec32.comp w
  let d : Dist := fun m i => endDist p (spec32.fee w) (unitFresh p) (unitFresh p) k n m i 0
  have eq : zD d S i = weighted w S k n i * (n.factorial : ℚ≥0)⁻¹ :=
    end_zeta p (spec32.fee w) (unitFresh p) (unitFresh p) S hS k n i
  have e : (n.factorial : ℚ) * (zD d S i : ℚ) = (weighted w S k n i : ℚ) := by
    rw [eq,NNRat.cast_mul,NNRat.cast_inv,NNRat.cast_natCast,mul_left_comm,
      mul_inv_cancel₀ (by positivity),mul_one]
  rw [←e,zD,NNRat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro m hm
  rw [selects_bits m (mem_range.mp hm) S hS]
  split <;> rfl

#print axioms scaled_mass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
