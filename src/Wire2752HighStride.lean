import Wire2752Read

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the high stride of the descriptor reader is the running product
of the descriptor radices. `Wire2752Read.image_read_fixed` and `image_read_path` take the stride
`highStart (layout k) i` from the reference layout; the image's code divides the high strip by the
radices of the descriptor rows one after another, so what it uses is the product of the radices
it divides by. This file closes that gap at the level of the data.
Statement first:
* `divDigits rs x`: the digits of `x` by iterated division, `x % r0`, then `(x / r0) % r1`, ...
  `divDigits_getD`: its digit `j` is `(x / (take j rs).prod) % rs[j]` (`Nat.div_div_eq_div_mul`),
  that is, iterated in-place division gives the mixed-radix digits of `readField`.
* `highStart_fixed`: for `j < 143`, `highStart (layout k) (j+1)` is the product of the radices
  of the descriptor rows `fixed 1, ..., fixed j`.
* `highStart_path`: for `i < 36`, `highStart (layout k) (144+i)` is the product of the 143 fixed
  radices times the radices of the first `i` entries of `pathRow k`.
* `fixed_radix_bounds`, `path_radix_bounds`: every descriptor radix is in `1 .. 2^28` (what
  `UnpackSpec.step_lt_word` needs, and `d <= 2^32` for the 64-bit remainder register).
The hypotheses are jointly satisfiable: the finite statements have none beyond the index bounds;
`divDigits_getD` holds for every `x`, `rs`, `j < rs.length`. -/

namespace Alias29.U2752.Wire
open Alias29.U2752.Verifier
set_option autoImplicit false

def divDigits : List Nat → Nat → List Nat
  | [], _ => []
  | r :: rs, x => (x % r) :: divDigits rs (x / r)

theorem divDigits_getD (rs : List Nat) :
    ∀ (x j : Nat), j < rs.length →
      (divDigits rs x).getD j 0 = (x / (rs.take j).prod) % rs.getD j 1 := by
  induction rs with
  | nil => intro x j hj; simp at hj
  | cons r rs ih =>
    intro x j hj
    cases j with
    | zero => simp [divDigits]
    | succ j =>
      have h := ih (x / r) j (by simpa using hj)
      simp only [divDigits, List.getD_cons_succ, List.take_succ_cons, List.prod_cons]
      rw [h, Nat.div_div_eq_div_mul]

theorem highStart_fixed : ∀ (k : Fin 4) (j : Fin 143),
    highStart (layout k) (j.val + 1) =
      ((List.range j.val).map fun m => (fixed (m + 1)).getD 0 0).prod := by
  decide +kernel

theorem highStart_path : ∀ (k : Fin 4) (i : Fin 36),
    highStart (layout k) (144 + i.val) =
      ((List.range 143).map fun m => (fixed (m + 1)).getD 0 0).prod *
        ((List.range i.val).map fun m => (pathRow k.val).getD (4 * m) 0).prod := by
  decide +kernel

theorem fixed_radix_bounds : ∀ j : Fin 143,
    1 ≤ (fixed (j.val + 1)).getD 0 0 ∧ (fixed (j.val + 1)).getD 0 0 ≤ 2 ^ 28 := by
  decide +kernel

theorem path_radix_bounds : ∀ (k : Fin 4) (i : Fin 36),
    1 ≤ (pathRow k.val).getD (4 * i.val) 0 ∧ (pathRow k.val).getD (4 * i.val) 0 ≤ 2 ^ 28 := by
  decide +kernel

#print axioms divDigits_getD
#print axioms highStart_fixed
#print axioms highStart_path
#print axioms fixed_radix_bounds
#print axioms path_radix_bounds
end Alias29.U2752.Wire
