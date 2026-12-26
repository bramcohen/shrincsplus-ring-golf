import Mathlib.Tactic.Ring

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the pure-number specification of the image's `divide` block
(VerifierImageCode 112-119), long division by a one-word radix over 32-bit limbs from the most
significant limb down, with the remainder carried into the next limb.
* `val ls` is the number whose limbs are `ls`, most significant first
  (`val (l :: ls) = l * 2^(32 * ls.length) + val ls`).
* `divLimbs d ls r` carries `r` into each step `x = r * 2^32 + limb`, emits `x / d` and keeps
  `x % d`; it returns the quotient limbs (most significant first) and the final remainder.
* `val_divLimbs`: for `d > 0`, `r < d` and limbs below `2^32`, the quotient value is
  `(r * 2^(32 n) + val ls) / d` and the remainder `(r * 2^(32 n) + val ls) % d`.
* `limb_lt`: every emitted limb is below `2^32` (so it fits the 32-bit store).
* `step_lt_word`: for a radix below `2^28`, `r < d` and `limb < 2^32`, `r * 2^32 + limb < 2^60`
  (the value the machine forms in a 64-bit register).
* `limbsBE n x` is the big-endian limb list of `x % 2^(32 n)`; `val_limbsBE`, `limbsBE_lt`,
  `limbsBE_length`; `divide_value`: for `x < 2^(32 n)` and `d > 0` the quotient limbs of
  `limbsBE n x` by `d` (from remainder 0) have value `x / d` and the remainder is `x % d`.
* `val_eq_zero`: the value is zero iff every limb is zero (the final canonical-encoding test
  of the unpack ORs the quotient limbs).
The hypotheses are jointly satisfiable: e.g. `d = 131`, `r = 0`, one limb `7`. -/

namespace Alias29.U2752.ImageUnpack
set_option autoImplicit false

def val : List Nat → Nat
  | [] => 0
  | l :: ls => l * 2^(32 * ls.length) + val ls

def divLimbs (d : Nat) : List Nat → Nat → List Nat × Nat
  | [], r => ([], r)
  | l :: ls, r =>
    let x := r * 2^32 + l
    let p := divLimbs d ls (x % d)
    (x / d :: p.1, p.2)

theorem divLimbs_length (d : Nat) : ∀ (ls : List Nat) (r : Nat), (divLimbs d ls r).1.length = ls.length
  | [], _ => rfl
  | l :: ls, r => by
    simp only [divLimbs, List.length_cons]
    rw [divLimbs_length d ls]

theorem split_div (x B V d : Nat) (hd : 0 < d) :
    (x * B + V) / d = x / d * B + ((x % d) * B + V) / d ∧
    (x * B + V) % d = ((x % d) * B + V) % d := by
  have h : x * B + V = ((x % d) * B + V) + d * (x / d * B) := by
    have := Nat.div_add_mod x d
    calc x * B + V = (d * (x / d) + x % d) * B + V := by rw [this]
      _ = ((x % d) * B + V) + d * (x / d * B) := by ring
  constructor
  · rw [h, Nat.add_mul_div_left _ _ hd, Nat.add_comm]
  · rw [h, Nat.add_mul_mod_self_left]

theorem val_divLimbs (d : Nat) (hd : 0 < d) : ∀ (ls : List Nat) (r : Nat), r < d →
    val (divLimbs d ls r).1 = (r * 2^(32 * ls.length) + val ls) / d ∧
    (divLimbs d ls r).2 = (r * 2^(32 * ls.length) + val ls) % d
  | [], r, hr => by
    simp only [divLimbs, val, List.length_nil, Nat.mul_zero, Nat.pow_zero, Nat.mul_one,
      Nat.add_zero]
    exact ⟨(Nat.div_eq_of_lt hr).symm, (Nat.mod_eq_of_lt hr).symm⟩
  | l :: ls, r, hr => by
    have ih := val_divLimbs d hd ls ((r * 2^32 + l) % d) (Nat.mod_lt _ hd)
    have e : r * 2^(32 * (ls.length + 1)) + (l * 2^(32 * ls.length) + val ls) =
        (r * 2^32 + l) * 2^(32 * ls.length) + val ls := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      ring
    have sd := split_div (r * 2^32 + l) (2^(32 * ls.length)) (val ls) d hd
    simp only [divLimbs, val, List.length_cons, divLimbs_length]
    rw [e, sd.1, sd.2, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

theorem limb_lt (d : Nat) (hd : 0 < d) : ∀ (ls : List Nat) (r : Nat), r < d →
    (∀ l ∈ ls, l < 2^32) → ∀ q ∈ (divLimbs d ls r).1, q < 2^32
  | [], _, _, _ => by
    intro q hq
    simp [divLimbs] at hq
  | l :: ls, r, hr, hl => by
    intro q hq
    have hl0 : l < 2^32 := hl l (by simp)
    have hx : r * 2^32 + l < 2^32 * d := by
      calc r * 2^32 + l < r * 2^32 + 2^32 := by omega
        _ = (r + 1) * 2^32 := by ring
        _ ≤ d * 2^32 := Nat.mul_le_mul_right _ hr
        _ = 2^32 * d := Nat.mul_comm _ _
    simp only [divLimbs, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact (Nat.div_lt_iff_lt_mul hd).mpr hx
    · exact limb_lt d hd ls ((r * 2^32 + l) % d) (Nat.mod_lt _ hd)
        (fun m hm => hl m (by simp [hm])) q hq

theorem step_lt_word (d r l : Nat) (hd : d ≤ 2^28) (hr : r < d) (hl : l < 2^32) :
    r * 2^32 + l < 2^60 := by
  calc r * 2^32 + l < r * 2^32 + 2^32 := by omega
    _ = (r + 1) * 2^32 := by ring
    _ ≤ 2^28 * 2^32 := Nat.mul_le_mul_right _ (by omega)
    _ = 2^60 := by norm_num

def limbsBE (n x : Nat) : List Nat :=
  (List.range n).reverse.map fun i => x / 2^(32 * i) % 2^32

theorem limbsBE_length (n x : Nat) : (limbsBE n x).length = n := by
  simp [limbsBE]

theorem limbsBE_succ (n x : Nat) :
    limbsBE (n + 1) x = (x / 2^(32 * n) % 2^32) :: limbsBE n x := by
  simp [limbsBE, List.range_succ]

theorem val_limbsBE : ∀ (n x : Nat), val (limbsBE n x) = x % 2^(32 * n)
  | 0, x => by simp [limbsBE, val]
  | n + 1, x => by
    rw [limbsBE_succ, val, limbsBE_length, val_limbsBE n x, Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mod_mul]
    ring

theorem limbsBE_lt (n x : Nat) : ∀ q ∈ limbsBE n x, q < 2^32 := by
  intro q hq
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
  exact Nat.mod_lt _ (Nat.two_pow_pos 32)

theorem divide_value (d n x : Nat) (hd : 0 < d) (hx : x < 2^(32 * n)) :
    val (divLimbs d (limbsBE n x) 0).1 = x / d ∧ (divLimbs d (limbsBE n x) 0).2 = x % d := by
  have hv := val_limbsBE n x
  rw [Nat.mod_eq_of_lt hx] at hv
  obtain ⟨a, b⟩ := val_divLimbs d hd (limbsBE n x) 0 hd
  rw [hv, Nat.zero_mul, Nat.zero_add] at a b
  exact ⟨a, b⟩

theorem val_eq_zero : ∀ ls : List Nat, val ls = 0 ↔ ∀ l ∈ ls, l = 0
  | [] => by simp [val]
  | l :: ls => by
    have hB : (2:Nat)^(32 * ls.length) ≠ 0 := (Nat.two_pow_pos _).ne'
    rw [val, Nat.add_eq_zero_iff, val_eq_zero ls]
    constructor
    · rintro ⟨h1, h2⟩ m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact (Nat.mul_eq_zero.mp h1).resolve_right hB
      · exact h2 m hm
    · intro h
      exact ⟨by rw [h l (by simp), Nat.zero_mul], fun m hm => h m (by simp [hm])⟩

#print axioms val_divLimbs
#print axioms limb_lt
#print axioms step_lt_word
#print axioms val_limbsBE
#print axioms divide_value
#print axioms val_eq_zero
end Alias29.U2752.ImageUnpack
