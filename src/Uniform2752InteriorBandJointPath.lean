import Uniform2752InteriorBandRoll

/-! A concrete path key for lags 9 through 13. For columns that
predate the tape there is no constraint on the represented point. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Target
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BandSites
set_option autoImplicit false

variable (w : Target) (s : ℕ) (y : ℤ)

theorem low_bits {a b : ℕ} (le : a ≤ b) :
    w.bits s b % 2^a = w.bits s a := by
  induction b,le using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (w.bits_lt s a)
  | succ b le ih =>
    rw [← Nat.mod_mod_of_dvd _ (pow_dvd_pow (2:ℕ) le),w.truncate,ih]

def pathAt (z : ℤ) (code : ℕ) (h : ℕ) :=
  let b := code % 2^(h+1)
  (z + 512 * b - (if b < 2^h then 3 * size (8+h) else 0)) % 2049

theorem path (h : ℕ) (hi : h < 4) (hs : 10+h ≤ s) :
    w.relative s y (10+h) = pathAt (w.start s y) (w.bits s 4) h := by
  rw [w.roll s y h hs]
  unfold pathAt
  rw [w.low_bits s (by omega : h+1 ≤ 4)]

theorem joint :
    ∃ code : Fin 16, (w.relative s y 9 = w.start s y ∨
      w.relative s y 9 = (w.start s y - 384) % 2049) ∧
      ∀ h < 4, 10+h ≤ s → w.relative s y (10+h) = pathAt (w.start s y) code h :=
  ⟨⟨w.bits s 4,w.bits_lt s 4⟩,w.guard_pair s y,w.path s y⟩

#print axioms joint
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Target
