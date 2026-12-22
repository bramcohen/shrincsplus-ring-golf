import Uniform2754LightTagFast
import Uniform2754LightStripCache

/-! UNTESTED. Init-only. A strip subtotal cache per load stored as packed rows, read by shift and mask. For each stage
`b` in `1..7` and width `i` one row `(w, packed)` holds the subtotals for `k = 0..q` as `packBase (2^w) f (q+1)`, low
digits first; width zero marks an absent row, so its stages stay computed. `unpackFast_packBase` is the digit read for
any row length, `stripCacheOf q pc` is the `StripCache` of `LightStripCache`, and `stripCacheOf_pack` gives
`some (f k)` for a properly packed row (and `none` for absent rows and for `b` outside `1..7`, `k > q`). No `sorry`. -/
namespace Uniform2754.LightLiveFit

theorem unpackFast_packBase (w : Nat) (hw : 0 < w) (f : Nat → Nat) (L : Nat)
    (hf : ∀ n, n < L → f n < 2^w) (n : Nat) (hn : n < L) :
    unpackFast w (packBase (2^w) f L) n = f n := by
  have hw' : w ≠ 0 := Nat.pos_iff_ne_zero.mp hw
  let g : Nat → Nat := fun m => if m < L then f m else 0
  have hg : ∀ m, g m < 2^w := by
    intro m
    by_cases h : m < L
    · simp only [g, if_pos h]; exact hf m h
    · simp only [g, if_neg h]; exact Nat.two_pow_pos w
  have hpack : packBase (2^w) f L = packBase (2^w) g L := by
    have : ∀ K, K ≤ L → packBase (2^w) f K = packBase (2^w) g K := by
      intro K
      induction K with
      | zero => intro _; rfl
      | succ K ih =>
        intro hK
        rw [packBase_succ, packBase_succ, ih (by omega)]
        simp only [g, if_pos (show K < L by omega)]
    exact this L (Nat.le_refl _)
  rw [unpackFast_eq]
  unfold unpackTag
  rw [if_neg hw', hpack]
  have := packBase_digit (2^w) (Nat.two_pow_pos w) g hg L n hn
  rw [this]
  simp only [g, if_pos hn]

/-- The strip cache from per-stage, per-width packed rows `(width, packed)` for `k = 0..q`. -/
def stripCacheOf (q : Nat) (pc : Nat → Fin 3 → Nat × Nat) :
    _root_.Uniform2754.LightNumericBill.StripCache :=
  fun b i k =>
    if b = 0 ∨ 7 < b ∨ (pc b i).1 = 0 ∨ q < k then none
    else some (unpackFast (pc b i).1 (pc b i).2 k)

theorem stripCacheOf_pack (q : Nat) (pc : Nat → Fin 3 → Nat × Nat) (b : Nat) (i : Fin 3)
    (hb : 1 ≤ b) (hb7 : b ≤ 7) (w : Nat) (hw : 0 < w) (f : Nat → Nat)
    (hf : ∀ k, k ≤ q → f k < 2^w) (h : pc b i = (w, packBase (2^w) f (q+1))) (k : Nat) (hk : k ≤ q) :
    stripCacheOf q pc b i k = some (f k) := by
  have hw' : w ≠ 0 := Nat.pos_iff_ne_zero.mp hw
  unfold stripCacheOf
  rw [h]
  simp only
  rw [if_neg (by omega)]
  rw [unpackFast_packBase w hw f (q+1) (fun n hn => hf n (by omega)) k (by omega)]

theorem stripCacheOf_absent (q : Nat) (pc : Nat → Fin 3 → Nat × Nat) (b : Nat) (i : Fin 3)
    (h : (pc b i).1 = 0) (k : Nat) : stripCacheOf q pc b i k = none := by
  unfold stripCacheOf
  rw [if_pos (Or.inr (Or.inr (Or.inl h)))]

#print axioms unpackFast_packBase
#print axioms stripCacheOf_pack
end Uniform2754.LightLiveFit
