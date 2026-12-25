import Uniform2752ScreenCensus

/-!
Pair coverage for the 2,752 rows using one multiply, add and OR per clipped
absorbing digit. A 64-bit word holds ten five-bit lanes. For a first-visit
threshold t, add 16 - min(t, 15) to min(digit, 10). Bit four now signals
a hit. No lane can reach 32, so no carry changes its neighbour.
-/

namespace Uniform2752.CountScreen.Coverage
open Uniform2753.CountScreen (Row)

private def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + 32 * pack n (fun j => f (j+1))

private theorem add_broadcast (n k : ℕ) (f : ℕ → ℕ) :
    pack n f + k * pack n (fun _ => 1) = pack n (fun j => f j + k) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pack, pack, ← ih]
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm k 32, Nat.mul_add]
    omega

private theorem guard_bit {n p : ℕ} (hp : p < n) (f : ℕ → ℕ) (hf : ∀ j, f j < 32) :
    (pack n f).testBit (5*p+4) = true ↔ 16 ≤ f p := by
  induction p generalizing n f with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pack, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
      have := hf 0
      omega
  | succ p ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [show 5*(p+1)+4 = 5*p+4+5 by omega, Nat.testBit_add, pack,
        show 2^5 = 32 by rfl, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (hf 0), zero_add]
      exact ih (by omega) (fun j => f (j+1)) (fun j => hf _)

/-- Two rows of nine constants. Only the parity of the layer matters. -/
def bias (l : ℕ) (i : Fin 9) : BitVec 64 :=
  .ofNat 64 (pack 10 fun p => 16 - min ((layer (l % 2)).cap p i) 15)

def spread : BitVec 64 := .ofNat 64 (pack 10 fun _ => 1)

/-- The even rows use nine pairs. Ignore the extra lane. -/
def required (l : ℕ) : BitVec 64 :=
  .ofNat 64 (pack ((layer (l % 2)).pairs + 3) fun _ => 16)

def flags (l : ℕ) (i : Fin 9) (x : BitVec 64) : BitVec 64 :=
  bias l i + (if x < 10#64 then x else 10#64) * spread

private theorem shapes : ∀ l < 4,
    (layer l).width < 2^64 ∧ (layer l).pairs + 3 ≤ 10 ∧
    (∀ p < (layer l).pairs + 3, ∀ i : Fin 9,
      (layer (l % 2)).cap p i = (layer l).cap p i ∧
        ((layer l).cap p i ≤ 10 ∨ (layer l).cap p i = (layer l).width)) := by
  decide +kernel

private theorem required_bit : ∀ l < 4, ∀ j < 64,
    ((required l).getLsbD j = true ↔ j % 5 = 4 ∧ j / 5 < (layer l).pairs + 3) := by
  decide +kernel

private theorem clip {x : ℕ} (hx : x < 2^64) :
    (if BitVec.ofNat 64 x < 10#64 then BitVec.ofNat 64 x else 10#64) =
      BitVec.ofNat 64 (min x 10) := by
  simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, show (10#64).toNat = 10 by rfl]
  split
  · rw [min_eq_left (by omega)]
  · rw [min_eq_right (by omega)]

theorem flags_bit {l p x : ℕ} (hl : l < 4) (hp : p < (layer l).pairs + 3)
    (i : Fin 9) (hx : x < (layer l).width) :
    (flags l i (.ofNat 64 x)).getLsbD (5*p+4) = true ↔ (layer l).cap p i ≤ x := by
  obtain ⟨hw, hn, ht⟩ := shapes l hl
  obtain ⟨e, h⟩ := ht p hp i
  have hs : 5*p+4 < 64 := by omega
  rw [flags, clip (hx.trans hw), spread, bias, ← BitVec.ofNat_mul, ← BitVec.ofNat_add,
    add_broadcast, BitVec.getLsbD_ofNat, decide_eq_true hs, Bool.true_and,
    guard_bit (hp.trans_le hn) _ (by intro j; omega), e]
  omega

/-- Accumulate all nine words. Only the final comparison masks the flags. -/
def scan (l : ℕ) (d : (layer l).Word) (is : List (Fin 9)) (acc : BitVec 64) : BitVec 64 :=
  is.foldl (fun a i => a ||| flags l i (.ofNat 64 (d (Fin.natAdd (layer l).plain i)))) acc

def wide (l : ℕ) (d : (layer l).Word) : Bool :=
  scan l d (List.finRange 9) 0 &&& required l == required l

theorem scan_bit {l p : ℕ} (hl : l < 4) (hp : p < (layer l).pairs + 3)
    {d : (layer l).Word} (hd : (layer l).Valid d) (is : List (Fin 9)) (a : BitVec 64) :
    (scan l d is a).getLsbD (5*p+4) = true ↔ a.getLsbD (5*p+4) = true ∨
      ∃ i ∈ is, (layer l).cap p i ≤ d (Fin.natAdd (layer l).plain i) := by
  induction is generalizing a with
  | nil => simp [scan]
  | cons i is ih =>
    have hi : d (Fin.natAdd (layer l).plain i) < (layer l).width := by
      simpa only [Row.widths, Fin.append_right, Row.back] using hd.1 (Fin.natAdd _ i)
    simp only [scan, List.foldl_cons] at ih ⊢
    rw [ih, BitVec.getLsbD_or, Bool.or_eq_true, flags_bit hl hp i hi, or_assoc]
    simp [List.mem_cons, or_and_right, exists_or]

theorem wide_iff {l : ℕ} (hl : l < 4) {d : (layer l).Word} (hd : (layer l).Valid d) :
    wide l d = true ↔ (layer l).Covers d := by
  have bit (p : ℕ) (hp : p < (layer l).pairs + 3) :
      (scan l d (List.finRange 9) 0).getLsbD (5*p+4) = true ↔
        Uniform2753.CountScreen.Hits (layer l).plain ((layer l).cap p) d := by
    simp [scan_bit hl hp hd, Uniform2753.CountScreen.Hits]
  rw [wide, beq_iff_eq]
  constructor
  · intro h p hp
    have := (shapes l hl).2.1
    have ha := (required_bit l hl (5*p+4) (by omega)).mpr (by omega)
    have he := congrArg (fun v : BitVec 64 => v.getLsbD (5*p+4)) h
    exact (bit p hp).mp (by simpa only [BitVec.getLsbD_and, ha, Bool.and_true] using he)
  · intro hc
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and]
    cases he : (required l).getLsbD j with
    | false => simp
    | true =>
      obtain ⟨hm, hp⟩ := (required_bit l hl j hj).mp he
      have hx := (bit (j/5) hp).mpr (hc _ hp)
      rwa [show j = 5*(j/5)+4 by omega, Bool.and_true]

#print axioms flags_bit
#print axioms scan_bit
#print axioms wide_iff
end Uniform2752.CountScreen.Coverage
