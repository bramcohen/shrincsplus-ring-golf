import UnpackSpec
import WordMem

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the memory-level specification of the image's `divide` loop
(VerifierImageCode 112-119): the in-place long division of the little-endian 32-bit limbs at
`base + 4 i` from the top limb down, each step `x = r * 2^32 + limb`, store `x / d` back
with a 32-bit store and carry `x % d`.
* `memLimbs s base k`: the limbs at indices `k-1, ..., 0` read with `getWord32`, most
  significant first (the list shape of `UnpackSpec.divLimbs`).
* `runDiv d base s k r`: the sequence of `k` steps on the machine state, returning the final
  state and the final remainder.
* `runDiv_spec`: for `0 < d`, `base % 4 = 0`, `r < d` and `base + 4 k < 2^64`, the limbs of the
  final state are the quotient limbs `(divLimbs d (2^32) (memLimbs s base k) r).1` and the
  remainder is `(divLimbs ..).2`.
* `runDiv_high`: the words at indices `>= k` are untouched; `memLimbs_set_ne`.
The hypotheses are jointly satisfiable: e.g. `d = 131`, `base = 0x6000`, `k = 51`, `r = 0`. -/

namespace Alias29.U2752.DivideMem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.WordMem Alias29.U2752.ImageUnpack
set_option autoImplicit false

@[irreducible] def addrOf (base i : Nat) : Word := BitVec.ofNat 64 (base + 4 * i)

def memLimbs (s : MachineState) (base : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => (s.getWord32 (addrOf base k)).toNat :: memLimbs s base k

def divStep (d base : Nat) (s : MachineState) (k r : Nat) : MachineState × Nat :=
  (s.setWord32 (addrOf base k)
      (BitVec.ofNat 32 ((r * 2 ^ 32 + (s.getWord32 (addrOf base k)).toNat) / d)),
    (r * 2 ^ 32 + (s.getWord32 (addrOf base k)).toNat) % d)

theorem divStep_fst (d base : Nat) (s : MachineState) (k r : Nat) :
    (divStep d base s k r).1 = s.setWord32 (addrOf base k)
      (BitVec.ofNat 32 ((r * 2 ^ 32 + (s.getWord32 (addrOf base k)).toNat) / d)) := rfl

theorem divStep_snd (d base : Nat) (s : MachineState) (k r : Nat) :
    (divStep d base s k r).2 = (r * 2 ^ 32 + (s.getWord32 (addrOf base k)).toNat) % d := rfl

attribute [irreducible] divStep

def iterStep (f : MachineState → Nat → Nat → MachineState × Nat) :
    MachineState → Nat → Nat → MachineState × Nat
  | s, 0, r => (s, r)
  | s, k + 1, r => iterStep f (f s k r).1 k (f s k r).2

theorem iterStep_zero (f : MachineState → Nat → Nat → MachineState × Nat) (s : MachineState)
    (r : Nat) : iterStep f s 0 r = (s, r) := rfl

theorem iterStep_succ (f : MachineState → Nat → Nat → MachineState × Nat) (s : MachineState)
    (k r : Nat) : iterStep f s (k + 1) r = iterStep f (f s k r).1 k (f s k r).2 := rfl

def runDiv (d base : Nat) : MachineState → Nat → Nat → MachineState × Nat :=
  iterStep (divStep d base)

theorem runDiv_zero (d base : Nat) (s : MachineState) (r : Nat) :
    runDiv d base s 0 r = (s, r) := iterStep_zero _ _ _

theorem runDiv_succ (d base : Nat) (s : MachineState) (k r : Nat) :
    runDiv d base s (k + 1) r =
      runDiv d base (divStep d base s k r).1 k (divStep d base s k r).2 :=
  iterStep_succ _ _ _ _

theorem memLimbs_zero (s : MachineState) (base : Nat) : memLimbs s base 0 = [] := rfl

theorem memLimbs_succ (s : MachineState) (base k : Nat) :
    memLimbs s base (k + 1) = (s.getWord32 (addrOf base k)).toNat :: memLimbs s base k := rfl

theorem addr_toNat (base i : Nat) (h : base + 4 * i < 2 ^ 64) :
    (addrOf base i).toNat = base + 4 * i := by
  unfold addrOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem addr_mod4 (base i : Nat) (hb : base % 4 = 0) (h : base + 4 * i < 2 ^ 64) :
    (addrOf base i).toNat % 4 = 0 := by
  rw [addr_toNat base i h]
  omega

theorem addr_ne (base i j : Nat) (hi : base + 4 * i < 2 ^ 64) (hj : base + 4 * j < 2 ^ 64)
    (hij : i ≠ j) : addrOf base i ≠ addrOf base j := by
  intro h
  have e := congrArg BitVec.toNat h
  rw [addr_toNat base i hi, addr_toNat base j hj] at e
  omega

set_option maxRecDepth 100000 in
theorem memLimbs_set_ne (s : MachineState) (base j : Nat) (v : BitVec 32) (hb : base % 4 = 0)
    (hj : base + 4 * j < 2 ^ 64) :
    ∀ k, k ≤ j → memLimbs (s.setWord32 (addrOf base j) v) base k = memLimbs s base k := by
  intro k
  induction k with
  | zero => intro _; rw [memLimbs_zero, memLimbs_zero]
  | succ k ih =>
    intro hk
    have hk' : base + 4 * k < 2 ^ 64 := by omega
    rw [memLimbs_succ, memLimbs_succ]
    rw [ih (by omega), getWord32_setWord32_ne s _ _ v (addr_mod4 base j hb hj)
      (addr_mod4 base k hb hk') (addr_ne base j k hj hk' (by omega))]

set_option maxRecDepth 100000 in
theorem runDiv_high (d base : Nat) (hb : base % 4 = 0) (i : Nat) (hi : base + 4 * i < 2 ^ 64) :
    ∀ k s r, k ≤ i →
      ((runDiv d base s k r).1).getWord32 (addrOf base i) = s.getWord32 (addrOf base i) := by
  intro k
  induction k with
  | zero =>
    intro s r _
    exact congrArg (fun p : MachineState × Nat => p.1.getWord32 (addrOf base i))
      (runDiv_zero d base s r)
  | succ k ih =>
    intro s r hk
    have hk' : base + 4 * k < 2 ^ 64 := by omega
    rw [runDiv_succ, ih _ _ (by omega), divStep_fst]
    exact getWord32_setWord32_ne s _ _ _ (addr_mod4 base k hb hk') (addr_mod4 base i hb hi)
      (addr_ne base k i hk' hi (by omega))

set_option maxRecDepth 100000 in
theorem runDiv_spec (d base : Nat) (hd : 0 < d) (hb : base % 4 = 0) :
    ∀ k s r, r < d → base + 4 * k < 2 ^ 64 →
      memLimbs (runDiv d base s k r).1 base k =
        (divLimbs d (2 ^ 32) (memLimbs s base k) r).1 ∧
      (runDiv d base s k r).2 = (divLimbs d (2 ^ 32) (memLimbs s base k) r).2 := by
  intro k
  induction k with
  | zero =>
    intro s r _ _
    rw [runDiv_zero, memLimbs_zero]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro s r hr hend
    have hk : base + 4 * k < 2 ^ 64 := by omega
    have hl : (s.getWord32 (addrOf base k)).toNat < 2 ^ 32 := (s.getWord32 (addrOf base k)).isLt
    obtain ⟨X, hX⟩ : ∃ X, X = r * 2 ^ 32 + (s.getWord32 (addrOf base k)).toNat := ⟨_, rfl⟩
    have hx : X / d < 2 ^ 32 := by
      rw [Nat.div_lt_iff_lt_mul hd, hX]
      calc r * 2 ^ 32 + (s.getWord32 (addrOf base k)).toNat < r * 2 ^ 32 + 2 ^ 32 := by omega
        _ = (r + 1) * 2 ^ 32 := by ring
        _ ≤ d * 2 ^ 32 := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hr)
        _ = 2 ^ 32 * d := Nat.mul_comm _ _
    have hv : (BitVec.ofNat 32 (X / d)).toNat = X / d := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
    have hrun : runDiv d base s (k + 1) r =
        runDiv d base (s.setWord32 (addrOf base k) (BitVec.ofNat 32 (X / d))) k (X % d) := by
      rw [hX, runDiv_succ, divStep_fst, divStep_snd]
    have hhigh := runDiv_high d base hb k hk k
      (s.setWord32 (addrOf base k) (BitVec.ofNat 32 (X / d))) (X % d) le_rfl
    have hnew : (runDiv d base (s.setWord32 (addrOf base k) (BitVec.ofNat 32 (X / d))) k
        (X % d)).1.getWord32 (addrOf base k) = BitVec.ofNat 32 (X / d) := by
      rw [hhigh]
      exact getWord32_setWord32_same s _ _
    have hmem : memLimbs (s.setWord32 (addrOf base k) (BitVec.ofNat 32 (X / d))) base k =
        memLimbs s base k := memLimbs_set_ne s base k _ hb hk k le_rfl
    obtain ⟨ih1, ih2⟩ := ih (s.setWord32 (addrOf base k) (BitVec.ofNat 32 (X / d))) (X % d)
      (Nat.mod_lt _ hd) (by omega)
    rw [hrun]
    refine ⟨?_, ?_⟩
    · simp only [memLimbs_succ, divLimbs, ← hX, hnew, hv, ih1, hmem]
    · simp only [memLimbs_succ, divLimbs, ← hX, ih2, hmem]

#print axioms runDiv_spec
#print axioms runDiv_high
end Alias29.U2752.DivideMem
