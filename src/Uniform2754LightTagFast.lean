import Uniform2754LightTagPack

/-! UNTESTED. Init-only. The packed tag reader with one shift and one mask per lookup instead of a power and a division:
`unpackFast w packed n = (packed >>> (w*n)) &&& (2^w - 1)` (zero for width zero). `unpackFast_eq` proves it equals
`unpackTag` using `Nat.shiftRight_eq_div_pow`, `Nat.and_two_pow_sub_one_eq_mod` and `Nat.pow_mul`; `packedFast` is the
cache built from it and `packedFast_eq` shows it is `packedCache`, so the earlier entry lemmas transfer. No `sorry`. -/
namespace Uniform2754.LightLiveFit

def unpackFast (w packed n : Nat) : Nat :=
  if w = 0 then 0 else (packed >>> (w*n)) &&& (2^w - 1)

theorem unpackFast_eq (w packed n : Nat) : unpackFast w packed n = unpackTag w packed n := by
  unfold unpackFast unpackTag
  by_cases hw : w = 0
  · simp only [hw, if_true]
  · simp only [hw, if_false]
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- The optional-entry cache read by shift and mask. -/
def packedFast (pc : Nat → Nat × Nat) : TagCache := fun m n =>
  if (pc m).1 = 0 ∨ 384 ≤ n then none else some (unpackFast (pc m).1 (pc m).2 n)

theorem packedFast_eq (pc : Nat → Nat × Nat) : packedFast pc = packedCache pc := by
  funext m n
  unfold packedFast packedCache
  rw [unpackFast_eq]

theorem packedFast_pack (pc : Nat → Nat × Nat) (m w : Nat) (hw : 0 < w) (f : Nat → Nat)
    (hf : ∀ n, n < 384 → f n < 2^w) (h : pc m = (w, packTag w f)) (n : Nat) (hn : n < 384) :
    packedFast pc m n = some (f n) := by
  rw [packedFast_eq]
  exact packedCache_pack pc m w hw f hf h n hn

#print axioms unpackFast_eq
#print axioms packedFast_pack
end Uniform2754.LightLiveFit
