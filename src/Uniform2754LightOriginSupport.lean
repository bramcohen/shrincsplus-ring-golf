import Uniform2754LightOriginPackedFold

/-! UNTESTED. The root only reads two bases per group and four hit
entries per group. All other entries may have arbitrary defaults. -/
namespace Uniform2754.LightOriginFold
open Uniform2754.LightRootRead

theorem sixSide_support {p r : Nat → Nat → Nat} {a b : Nat → Nat}
    (base : ∀ g < 6, ∀ j < 2, p g j = r g j)
    (hits : ∀ j < 24, a j = b j) (W : Reader) (k s : Nat) (h : Bool) :
    sixSide p a W k s h = sixSide r b W k s h := by
  let g := 3*h.toNat + min s 2
  have hg : g < 6 := by
    unfold g
    cases h <;> simp [Bool.toNat] <;> omega
  have same (t : Nat) (ht : t < 4) :
      a (4*g + if s = k then 0 else t) = b (4*g + if s = k then 0 else t) :=
    hits _ (by split <;> omega)
  unfold g at same hg
  simp only [sixSide, same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide),
    base _ hg 0 (by decide), base _ hg 1 (by decide)]

theorem packedFold_support {p r : Nat → Nat → Nat} {a b : Nat → Nat}
    (base : ∀ g < 6, ∀ j < 2, p g j = r g j)
    (hits : ∀ j < 24, a j = b j) (P : Packed) (q u R : Nat) :
    packedFold P q u R p a = packedFold P q u R r b := by
  have row : sixRow p a P.read = sixRow r b P.read := by
    funext k
    simp only [sixRow, sixSide_support base hits]
  simp only [packedFold_eq, sixCore, row]

#print axioms packedFold_support
end Uniform2754.LightOriginFold
