import Uniform2754IncompleteSeedBill
import Uniform2754IncompleteSeedLink
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
open Finset Contacts Terminal Reentry.Partial
open _root_.Uniform2754.IncompleteEndFold
open _root_.Alias29.FastEnd (layouts ways)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
open _root_.Uniform2754.IncompleteLaw (spec32)

open _root_.Uniform2754.IncompleteSeedLink

theorem seed_of_words (first : WordLaw 9) (second : WordLaw 10) : SeedChecks := by
  intro k h cap
  apply NNRat.coe_le_coe.mp
  rw [seed_terminal k h cap,←words_table first second k h cap,mul_comm]
  exact le_of_eq (mul_div_cancel_right₀ _ (by positivity)).symm

#print axioms seed_of_words
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
