import Uniform2754LightStripPack

/-! UNTESTED. Init-only. A generic optional packed row lookup for the tail fields (slots, extra, hits and similar rows).
`optRow w packed L f n` is `f n` when the width is zero or `L <= n`, and `unpackFast w packed n` otherwise.
`optRow_eq` proves `optRow w packed L f = f` from the digit checks `unpackFast w packed n = f n` for `n < L` at positive
width, so a retained row needs checking only on its own digits and an absent row costs nothing. `optRow_packBase` is the
case of a properly packed row (digits read back by `unpackFast_packBase`, entries below the radix). No `sorry`. -/
namespace Uniform2754.LightLiveFit

def optRow (w packed L : Nat) (f : Nat → Nat) (n : Nat) : Nat :=
  if w = 0 ∨ L ≤ n then f n else unpackFast w packed n

theorem optRow_eq (w packed L : Nat) (f : Nat → Nat)
    (ok : 0 < w → ∀ n, n < L → unpackFast w packed n = f n) : optRow w packed L f = f := by
  funext n
  unfold optRow
  by_cases h : w = 0 ∨ L ≤ n
  · rw [if_pos h]
  · rw [if_neg h]
    exact ok (Nat.pos_of_ne_zero (fun hw => h (Or.inl hw))) n (by omega)

theorem optRow_zero (packed L : Nat) (f : Nat → Nat) : optRow 0 packed L f = f :=
  optRow_eq 0 packed L f (fun h => absurd h (Nat.lt_irrefl 0))

theorem optRow_packBase (w : Nat) (hw : 0 < w) (L : Nat) (f : Nat → Nat)
    (hf : ∀ n, n < L → f n < 2^w) : optRow w (packBase (2^w) f L) L f = f :=
  optRow_eq w _ L f (fun _ n hn => unpackFast_packBase w hw f L hf n hn)

#print axioms optRow_eq
#print axioms optRow_packBase
end Uniform2754.LightLiveFit
