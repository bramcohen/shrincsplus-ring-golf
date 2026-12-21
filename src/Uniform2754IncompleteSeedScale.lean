import Uniform2754IncompleteSeedGroup
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
open Finset Contacts Terminal Reentry.Partial
open _root_.Uniform2754.IncompleteEndFold
open _root_.Alias29.FastEnd (layouts ways)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
open _root_.Uniform2754.IncompleteLaw (spec32)


def scaled (v : Masks.Mask) (k n i : ℕ) := (n.factorial : ℚ) * required v k n i

theorem pair_scale (k h n i a b : ℕ) (hn : n ≤ h) (ha : a ≤ h-n) :
    (h.factorial : ℚ) * terminalPair k n i a b (h-n-a) =
    ∑ v : Masks.Mask × Masks.Mask, (h.choose n : ℚ) * (scaled v.1 k n i *
      (( (h-n).choose a : ℚ) * (scaled v.2 i a b *
        terminalPrice8 (degree4 v.1 + degree4 v.2) b (h-n-a)))) := by
  have fact (x y : ℕ) (hy : y ≤ x) :
      (x.choose y : ℚ) * y.factorial * (x-y).factorial = x.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hy
  rw [←fact h n hn,←fact (h-n) a ha,mul_assoc _ _ (terminalPair ..),mul_assoc _ _ (terminalPair ..),
    maskPair,mul_sum,mul_sum]
  apply sum_congr rfl
  intro v _
  unfold scaled
  ring

#print axioms pair_scale
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
