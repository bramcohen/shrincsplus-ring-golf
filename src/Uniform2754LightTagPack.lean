import Uniform2754LightTagCache
import Uniform2754LightCost

/-! UNTESTED. Init-only dense encoding of the retained tag rows. A row of 384 entries is one natural number
`packTag w f = sum over n < 384 of f n * (2^w)^n`, low digits first, with a width `w` chosen per row; width zero means the
row is absent. `unpackTag w packed n` reads digit `n` as `packed / (2^w)^n % 2^w` (and `0` for width zero).
`unpackTag_pack` shows the reader returns each entry of a packed row whose values are below the radix `2^w`.
`packedCache pc` turns a per-stage pair (width, packed) into the optional-entry `TagCache` of `LightTagCache`, and
`packedCache_pack` shows its entries for a properly packed stage. No `sorry`. -/
namespace Uniform2754.LightLiveFit
open Uniform2754.LightCost (sumTo)

/-- The first `L` entries of `f` packed in base `D`, low digits first. -/
def packBase (D : Nat) (f : Nat → Nat) (L : Nat) : Nat := sumTo (fun n => f n * D^n) L

theorem packBase_succ (D : Nat) (f : Nat → Nat) (L : Nat) :
    packBase D f (L+1) = packBase D f L + f L * D^L := rfl

theorem packBase_lt (D : Nat) (f : Nat → Nat) (hf : ∀ n, f n < D) (L : Nat) :
    packBase D f L < D^L := by
  induction L with
  | zero => show 0 < 1; exact Nat.one_pos
  | succ L ih =>
    rw [packBase_succ]
    have h1 : packBase D f L + f L * D^L < D^L + f L * D^L := Nat.add_lt_add_right ih _
    have h2 : D^L + f L * D^L = (f L + 1) * D^L := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have h3 : (f L + 1) * D^L ≤ D * D^L := Nat.mul_le_mul_right _ (hf L)
    have h4 : D * D^L = D^(L+1) := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

theorem packBase_digit (D : Nat) (hD : 0 < D) (f : Nat → Nat) (hf : ∀ n, f n < D) (L : Nat) :
    ∀ n, n < L → (packBase D f L / D^n) % D = f n := by
  induction L with
  | zero => intro n hn; exact absurd hn (Nat.not_lt_zero _)
  | succ L ih =>
    intro n hn
    rw [packBase_succ]
    by_cases hlt : n < L
    · obtain ⟨e, he⟩ : ∃ e, L = n + 1 + e := ⟨L - n - 1, by omega⟩
      have key : f L * D^L = D^n * (D * (f L * D^e)) := by
        rw [he, Nat.pow_add, Nat.pow_succ]
        ac_rfl
      rw [key, Nat.add_mul_div_left _ _ (Nat.pow_pos hD)]
      rw [Nat.add_mul_mod_self_left]
      exact ih n hlt
    · have hnL : n = L := by omega
      subst hnL
      have hpos : 0 < D^n := Nat.pow_pos hD
      have hlow : packBase D f n / D^n = 0 := Nat.div_eq_of_lt (packBase_lt D f hf n)
      rw [Nat.mul_comm (f n) (D^n), Nat.add_mul_div_left _ _ hpos, hlow, Nat.zero_add]
      exact Nat.mod_eq_of_lt (hf n)

/-- One dense tag row: 384 entries in base `2^w`. -/
def packTag (w : Nat) (f : Nat → Nat) : Nat := packBase (2^w) f 384

/-- Digit `n` of a packed row; width zero is an absent row and reads as zero. -/
def unpackTag (w packed n : Nat) : Nat := if w = 0 then 0 else (packed / (2^w)^n) % 2^w

theorem unpackTag_absent (packed n : Nat) : unpackTag 0 packed n = 0 := by
  simp [unpackTag]

theorem unpackTag_pack (w : Nat) (hw : 0 < w) (f : Nat → Nat) (hf : ∀ n, n < 384 → f n < 2^w)
    (n : Nat) (hn : n < 384) : unpackTag w (packTag w f) n = f n := by
  have hw' : w ≠ 0 := Nat.pos_iff_ne_zero.mp hw
  -- entries beyond 384 are replaced by zero so that the bound holds for all indices
  let g : Nat → Nat := fun m => if m < 384 then f m else 0
  have hg : ∀ m, g m < 2^w := by
    intro m
    by_cases h : m < 384
    · simp only [g, if_pos h]; exact hf m h
    · simp only [g, if_neg h]; exact Nat.two_pow_pos w
  have hpack : packTag w f = packBase (2^w) g 384 := by
    unfold packTag
    have : ∀ L, L ≤ 384 → packBase (2^w) f L = packBase (2^w) g L := by
      intro L
      induction L with
      | zero => intro _; rfl
      | succ L ih =>
        intro hL
        rw [packBase_succ, packBase_succ, ih (by omega)]
        simp only [g, if_pos (show L < 384 by omega)]
    exact this 384 (Nat.le_refl _)
  unfold unpackTag
  rw [if_neg hw', hpack]
  have := packBase_digit (2^w) (Nat.two_pow_pos w) g hg 384 n hn
  rw [this]
  simp only [g, if_pos hn]

/-- Per-stage packed rows as an optional-entry tag cache: absent for width zero or an index outside the row. -/
def packedCache (pc : Nat → Nat × Nat) : TagCache := fun m n =>
  if (pc m).1 = 0 ∨ 384 ≤ n then none else some (unpackTag (pc m).1 (pc m).2 n)

theorem packedCache_pack (pc : Nat → Nat × Nat) (m w : Nat) (hw : 0 < w) (f : Nat → Nat)
    (hf : ∀ n, n < 384 → f n < 2^w) (h : pc m = (w, packTag w f)) (n : Nat) (hn : n < 384) :
    packedCache pc m n = some (f n) := by
  have hw' : w ≠ 0 := Nat.pos_iff_ne_zero.mp hw
  unfold packedCache
  rw [h]
  simp only
  rw [if_neg (by omega), unpackTag_pack w hw f hf n hn]

theorem packedCache_absent (pc : Nat → Nat × Nat) (m : Nat) (h : (pc m).1 = 0) (n : Nat) :
    packedCache pc m n = none := by
  unfold packedCache
  rw [if_pos (Or.inl h)]

#print axioms packBase_digit
#print axioms unpackTag_pack
#print axioms packedCache_pack
end Uniform2754.LightLiveFit
