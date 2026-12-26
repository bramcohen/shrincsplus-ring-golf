import Mathlib.Tactic.Ring

/-! Statement and proofs; built by the lead before landing.

Adapted from the first push `us` (same statements, rebuilt over an abstract base `B` so that
the kernel never unfolds `2^32` inside the recursive definitions; changes: base `B` is a
parameter of every definition, proofs by `induction` in tactic mode, `B := 2^32` is
substituted only in the final one-line theorems).
New module (no old counterpart): the pure-number specification of the image's `divide` block
(VerifierImageCode 112-119), long division by a one-word radix over limbs of base `B`
(`B = 2^32` on the machine) from the most significant limb down, carrying the remainder.
* `valB B ls` is the number with limbs `ls`, most significant first
  (`valB B (l :: ls) = l * B^ls.length + valB B ls`).
* `divLimbs d B ls r` carries `r` into each step `x = r * B + limb`, emits `x / d`, keeps
  `x % d`; returns the quotient limbs and the final remainder.
* `val_divLimbs`: for `d > 0`, `r < d`: quotient value `(r * B^n + valB B ls) / d`, remainder
  `(r * B^n + valB B ls) % d`.
* `limb_lt`: for `0 < B`, `r < d` and limbs `< B`, every emitted limb is `< B`.
* `step_lt_word`: radix `<= 2^28`, `r < d`, `limb < 2^32` gives `r * 2^32 + limb < 2^60`.
* `limbsBE B n x`: big-endian limbs of `x % B^n`; `val_limbsBE`, `limbsBE_lt`,
  `limbsBE_length`; `divide_value`: for `x < B^n` the quotient limbs of `limbsBE B n x` from
  remainder 0 have value `x / d` and remainder `x % d`.
* `val_eq_zero`: the value is zero iff every limb is zero (the final canonical-encoding test).
* `divide_value32`, `limb_lt32`: the statements at `B = 2^32`.
The hypotheses are jointly satisfiable: e.g. `d = 131`, `B = 2^32`, `r = 0`, one limb `7`. -/

namespace Alias29.U2752.ImageUnpack
set_option autoImplicit false

def valB (B : Nat) : List Nat → Nat
  | [] => 0
  | l :: ls => l * B ^ ls.length + valB B ls

def divLimbs (d B : Nat) : List Nat → Nat → List Nat × Nat
  | [], r => ([], r)
  | l :: ls, r =>
    let x := r * B + l
    let p := divLimbs d B ls (x % d)
    (x / d :: p.1, p.2)

theorem divLimbs_length (d B : Nat) (ls : List Nat) : ∀ r : Nat, (divLimbs d B ls r).1.length = ls.length := by
  induction ls with
  | nil => intro r; rfl
  | cons l ls ih =>
    intro r
    simp only [divLimbs, List.length_cons]
    rw [ih]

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

theorem val_divLimbs (d B : Nat) (hd : 0 < d) (ls : List Nat) : ∀ r : Nat, r < d →
    valB B (divLimbs d B ls r).1 = (r * B ^ ls.length + valB B ls) / d ∧
    (divLimbs d B ls r).2 = (r * B ^ ls.length + valB B ls) % d := by
  induction ls with
  | nil =>
    intro r hr
    simp only [divLimbs, valB, List.length_nil, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    exact ⟨(Nat.div_eq_of_lt hr).symm, (Nat.mod_eq_of_lt hr).symm⟩
  | cons l ls ih =>
    intro r hr
    have ih' := ih ((r * B + l) % d) (Nat.mod_lt _ hd)
    have e : r * B ^ (ls.length + 1) + (l * B ^ ls.length + valB B ls) =
        (r * B + l) * B ^ ls.length + valB B ls := by
      rw [Nat.pow_succ]
      ring
    have sd := split_div (r * B + l) (B ^ ls.length) (valB B ls) d hd
    simp only [divLimbs, valB, List.length_cons, divLimbs_length]
    rw [e, sd.1, sd.2, ih'.1, ih'.2]
    exact ⟨rfl, rfl⟩

theorem limb_lt (d B : Nat) (hd : 0 < d) (ls : List Nat) : ∀ r : Nat, r < d →
    (∀ l ∈ ls, l < B) → ∀ q ∈ (divLimbs d B ls r).1, q < B := by
  induction ls with
  | nil =>
    intro r _ _ q hq
    simp [divLimbs] at hq
  | cons l ls ih =>
    intro r hr hl q hq
    have hl0 : l < B := hl l (by simp)
    have hx : r * B + l < B * d := by
      calc r * B + l < r * B + B := by omega
        _ = (r + 1) * B := by ring
        _ ≤ d * B := Nat.mul_le_mul_right _ hr
        _ = B * d := Nat.mul_comm _ _
    simp only [divLimbs, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact (Nat.div_lt_iff_lt_mul hd).mpr hx
    · exact ih ((r * B + l) % d) (Nat.mod_lt _ hd) (fun m hm => hl m (by simp [hm])) q hq

theorem step_lt_word (d r l : Nat) (hd : d ≤ 2^28) (hr : r < d) (hl : l < 2^32) :
    r * 2^32 + l < 2^60 := by
  calc r * 2^32 + l < r * 2^32 + 2^32 := by omega
    _ = (r + 1) * 2^32 := by ring
    _ ≤ 2^28 * 2^32 := Nat.mul_le_mul_right _ (by omega)
    _ = 2^60 := by norm_num

def limbsBE (B n x : Nat) : List Nat :=
  (List.range n).reverse.map fun i => x / B ^ i % B

theorem limbsBE_length (B n x : Nat) : (limbsBE B n x).length = n := by
  simp [limbsBE]

theorem limbsBE_succ (B n x : Nat) :
    limbsBE B (n + 1) x = (x / B ^ n % B) :: limbsBE B n x := by
  simp [limbsBE, List.range_succ]

theorem val_limbsBE (B x : Nat) (n : Nat) : valB B (limbsBE B n x) = x % B ^ n := by
  induction n with
  | zero => simp [limbsBE, valB, Nat.mod_one]
  | succ n ih =>
    rw [limbsBE_succ, valB, limbsBE_length, ih, Nat.pow_succ, Nat.mod_mul]
    ring

theorem limbsBE_lt (B n x : Nat) (hB : 0 < B) : ∀ q ∈ limbsBE B n x, q < B := by
  intro q hq
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
  exact Nat.mod_lt _ hB

theorem divide_value (d B n x : Nat) (hd : 0 < d) (hx : x < B ^ n) :
    valB B (divLimbs d B (limbsBE B n x) 0).1 = x / d ∧
    (divLimbs d B (limbsBE B n x) 0).2 = x % d := by
  have hv := val_limbsBE B x n
  rw [Nat.mod_eq_of_lt hx] at hv
  obtain ⟨a, b⟩ := val_divLimbs d B hd (limbsBE B n x) 0 hd
  rw [hv, Nat.zero_mul, Nat.zero_add] at a b
  exact ⟨a, b⟩

theorem val_eq_zero (B : Nat) (hB : 0 < B) (ls : List Nat) : valB B ls = 0 ↔ ∀ l ∈ ls, l = 0 := by
  induction ls with
  | nil => simp [valB]
  | cons l ls ih =>
    have hP : B ^ ls.length ≠ 0 := pow_ne_zero _ hB.ne'
    rw [valB, Nat.add_eq_zero_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩ m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact (Nat.mul_eq_zero.mp h1).resolve_right hP
      · exact h2 m hm
    · intro h
      exact ⟨by rw [h l (by simp), Nat.zero_mul], fun m hm => h m (by simp [hm])⟩

theorem divide_value32 (d n x : Nat) (hd : 0 < d) (hx : x < (2^32) ^ n) :
    valB (2^32) (divLimbs d (2^32) (limbsBE (2^32) n x) 0).1 = x / d ∧
    (divLimbs d (2^32) (limbsBE (2^32) n x) 0).2 = x % d :=
  divide_value d (2^32) n x hd hx

theorem limb_lt32 (d n x : Nat) (hd : 0 < d) :
    ∀ q ∈ (divLimbs d (2^32) (limbsBE (2^32) n x) 0).1, q < 2^32 :=
  limb_lt d (2^32) hd _ 0 hd (limbsBE_lt (2^32) n x (Nat.two_pow_pos 32))

#print axioms val_divLimbs
#print axioms limb_lt
#print axioms step_lt_word
#print axioms val_limbsBE
#print axioms divide_value
#print axioms val_eq_zero
#print axioms divide_value32
#print axioms limb_lt32
end Alias29.U2752.ImageUnpack
