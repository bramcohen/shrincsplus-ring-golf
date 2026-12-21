import Uniform2754IncompleteSeedMasks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
open Finset Contacts Terminal Reentry.Partial
open _root_.Uniform2754.IncompleteEndFold
open _root_.Alias29.FastEnd (layouts ways)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

theorem bits_cover (v : Masks.Mask) : ∃ S < 16, v = bits S := by
  have all : ∀ a b c d : Bool, ∃ S < 16, a = bits S 0 ∧ b = bits S 1 ∧
      c = bits S 2 ∧ d = bits S 3 := by decide +kernel
  obtain ⟨S,hS,h0,h1,h2,h3⟩ := all (v 0) (v 1) (v 2) (v 3)
  refine ⟨S,hS,?_⟩
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem selects_bits : ∀ m < 16, ∀ S < 16, selects m (bits S) ↔ m &&& S = S := by
  unfold selects
  decide +kernel

#print axioms selects_bits
#print axioms bits_cover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
