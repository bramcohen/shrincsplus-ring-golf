import Uniform2754IncompleteSeedPoly
import Uniform2754IncompleteSeedMass
import Uniform2754IncompleteSeedBill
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

def MeanLaw (t : Fin 11) := ∀ S < 16, ∀ k n u z : ℕ,
    (∑ w ∈ range spec32.count, (spec32.fee w : ℚ) *
       (_root_.Uniform2754.IncompleteEndFold.pick (live (spec32.comp w) 0) S k u : ℚ) *
       (_root_.Uniform2754.IncompleteEndFold.pick (unitFresh (spec32.comp w)) S n z : ℚ)) =
    moment8 k n u z t (bits S)

theorem word_of_mean {t : Fin 11} (law : MeanLaw t) : WordLaw t := by
  intro v k n F
  obtain ⟨S,hS,rfl⟩ := bits_cover v
  simp only [scaled_mass S hS,sum_mul]
  rw [sum_comm]
  have h (w : ℕ) :
      (∑ i ∈ range (n+k+1), (weighted w S k n i : ℚ) * F i) =
      ∑ u ∈ range (k+1), ∑ z ∈ range (n+1), (spec32.fee w : ℚ) *
       (_root_.Uniform2754.IncompleteEndFold.pick (live (spec32.comp w) 0) S k u : ℚ) *
       (_root_.Uniform2754.IncompleteEndFold.pick (unitFresh (spec32.comp w)) S n z : ℚ) * F (u+z) :=
    weighted_sum (live (spec32.comp w) 0) (unitFresh (spec32.comp w)) (spec32.fee w) S k n F
  simp only [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [←sum_mul,law S hS]

#print axioms word_of_mean
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
