import DivideMem

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the zero-above-span invariant of the image's `divide` loop
(VerifierImageCode 112-119; D1 of the unpack list). After each field's division the code
drops the top limb when it is zero (`x11 -= 4`), so the span `k` varies; this file shows the
limbs above the span stay zero and the value does not depend on the span.
Statement first:
* `ZeroAbove s base k n`: every 32-bit limb at index `i` with `k <= i < n` is zero.
* `zeroAbove_runDiv`: `runDiv` on the span `k` keeps `ZeroAbove s base k n` (from `runDiv_high`),
  for `base % 4 = 0` and `base + 4 n <= 2^64`.
* `zeroAbove_trim`: if `ZeroAbove s base k n`, `0 < k` and the limb at index `k - 1` is zero, then
  `ZeroAbove s base (k - 1) n` (the trim step `x11 -= 4`).
* `top_toNat`: the limb at index `k` is the head of `memLimbs s base (k + 1)`, so after
  `runDiv_spec` the trim test is on the head of the quotient limbs.
* `valB_span`: if `ZeroAbove s base k (k + m)`, the value of the limbs over span `k + m` equals
  the value over span `k` (`valB B`, for every base `B`).
The hypotheses are jointly satisfiable: the all-zero memory satisfies every `ZeroAbove`. -/

namespace Alias29.U2752.DivideMem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.WordMem Alias29.U2752.ImageUnpack
set_option autoImplicit false

def ZeroAbove (s : MachineState) (base k n : Nat) : Prop :=
  ∀ i, k ≤ i → i < n → s.getWord32 (addrOf base i) = 0

theorem zeroAbove_runDiv (d base : Nat) (hb : base % 4 = 0) (k n : Nat)
    (hn : base + 4 * n ≤ 2 ^ 64) (s : MachineState) (r : Nat) (h : ZeroAbove s base k n) :
    ZeroAbove (runDiv d base s k r).1 base k n := fun i hki hin =>
  (runDiv_high d base hb i (by omega) k s r hki).trans (h i hki hin)

theorem zeroAbove_trim (s : MachineState) (base k n : Nat) (hk : 0 < k)
    (h : ZeroAbove s base k n) (top : s.getWord32 (addrOf base (k - 1)) = 0) :
    ZeroAbove s base (k - 1) n := by
  intro i hi hin
  rcases Nat.eq_or_lt_of_le hi with e | lt
  · subst e
    exact top
  · exact h i (by omega) hin

theorem top_toNat (s : MachineState) (base k : Nat) :
    (s.getWord32 (addrOf base k)).toNat = (memLimbs s base (k + 1)).headD 0 := by
  rw [memLimbs_succ]
  rfl

theorem valB_span (B : Nat) (s : MachineState) (base k : Nat) :
    ∀ m, ZeroAbove s base k (k + m) →
      valB B (memLimbs s base (k + m)) = valB B (memLimbs s base k) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    have h0 : s.getWord32 (addrOf base (k + m)) = 0 := h (k + m) (by omega) (by omega)
    have h1 := ih (fun i h1 h2 => h i h1 (by omega))
    show valB B (memLimbs s base (k + m + 1)) = _
    rw [memLimbs_succ, valB, h0]
    simpa using h1

#print axioms zeroAbove_runDiv
#print axioms zeroAbove_trim
#print axioms top_toNat
#print axioms valB_span
end Alias29.U2752.DivideMem
