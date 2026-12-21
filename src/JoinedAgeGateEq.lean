import JoinedAgeGate
import Uniform2754ChainRadiusProofPalette
import Alias29Radix

namespace JoinedAge.Gate
open Short2755.Primary.RootGame.Alias29.Reentry Paired Paired.Duty

theorem mass_eq (w : Window) (u b q E L : ℕ) :
    mass (den u b) (num u b) q w.k w.x w.y w.z w.ty w.tz E L =
      RefinedGate.integerBlock w u b q E L := by
  simp only [RefinedGate.integerBlock, blockProduct, one_pow, one_mul]
  rfl

private theorem digit (r z j : ℕ) : z / r^j % r = Alias29.Radix.unpack r z j := by
  induction j generalizing z with
  | zero => simp [Alias29.Radix.unpack]
  | succ j ih => rw [Alias29.Radix.unpack, ← ih, Nat.div_div_eq_div_mul, pow_succ']

theorem word_eq (w : Window) (u b q j : ℕ) :
    word (den u b) (num u b) q w.k w.x w.y w.z w.ty w.tz j =
      Alias29.Radix.unpack (RefinedGate.capBase w u b q) (RefinedGate.capCode w u b q) j := by
  simp only [word, base, mass_eq, digit, RefinedGate.capCode, RefinedGate.capBase]

#print axioms word_eq
end JoinedAge.Gate
