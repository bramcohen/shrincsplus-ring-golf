import DivideSpan
import DivideLoop

/-! Interpret the loop's aligned words and quotient OR. The active
span may include leading zero limbs, even after the one-word trim. -/
namespace Alias29.U2752.Verifier.FirstDivide
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open DivideMem DivideLoop ImageUnpack
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {s t : MachineState} {k m d x : Nat}

def value (s : MachineState) (k : Nat) := valB (2^32) (memLimbs s 0x6000 k)

private theorem length (s : MachineState) (k : Nat) :
    (memLimbs s 0x6000 k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [memLimbs_succ, List.length_cons, ih]

private theorem value_succ (s : MachineState) (k : Nat) :
    value s (k+1) = (2^32)^k * (s.getWord32 (addrOf 0x6000 k)).toNat + value s k := by
  unfold value
  rw [memLimbs_succ, valB, length, Nat.mul_comm]

theorem fits (s : MachineState) (k : Nat) : value s k < (2^32)^k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    let a := (s.getWord32 (addrOf 0x6000 k)).toNat
    have bound : a + 1 ≤ 2^32 := (s.getWord32 _).isLt
    rw [value_succ, Nat.pow_succ _ k]
    exact (Nat.add_lt_add_left ih _).trans_le (by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ bound)

theorem top (s : MachineState) (k : Nat) :
    (s.getWord32 (addrOf 0x6000 k)).toNat = value s (k+1) / (2^32)^k := by
  rw [value_succ, Nat.mul_add_div (pow_pos (by decide) _), Nat.div_eq_of_lt (fits s k),
    Nat.add_zero]

/-- At any span, the value determines every physical limb, including
leading zeros. -/
theorem decode (s : MachineState) (k : Nat) :
    memLimbs s 0x6000 k = limbsBE (2^32) k (value s k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have lo : value s (k+1) % (2^32)^k = value s k := by
      rw [value_succ, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (fits s k)]
    rw [memLimbs_succ, limbsBE_succ, ← top, Nat.mod_eq_of_lt (s.getWord32 _).isLt, ih, ← lo]
    congr 1
    unfold limbsBE
    apply List.map_congr_left
    intro i hi
    have lt := List.mem_range.mp (List.mem_reverse.mp hi)
    have split : (2^32)^k = (2^32)^i * (2^32)^(k-i) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le lt.le]
    rw [split, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]

private theorem limbs_eq (h : WEq s t) (hk : k ≤ 51) :
    memLimbs s 0x6000 k = memLimbs t 0x6000 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [memLimbs_succ, memLimbs_succ, ih (by omega),
      h _ (addr_mod4 _ _ (by decide) (by omega))]

theorem value_eq (h : WEq s t) (hk : k ≤ 51) : value s k = value t k :=
  congrArg (valB _) (limbs_eq h hk)

theorem zero_eq (h : WEq s t) (hz : ZeroAbove t 0x6000 k 51) :
    ZeroAbove s 0x6000 k 51 := by
  intro i hi hn
  rw [h _ (addr_mod4 _ _ (by decide) (by omega)), hz i hi hn]

/-- The OR uses the full DIVU results. Each is small enough that
conversion to a 64-bit word cannot turn a nonzero limb into zero. -/
private theorem orQ_zero_iff (d : Nat) (hd : 0 < d) (bound : d ≤ 2^28)
    (k : Nat) (hk : k ≤ 51) (s : MachineState) (r : Nat) (hr : r < d) :
    orQ d 0x6000 s k r = 0#64 ↔
      ∀ l ∈ (divLimbs d (2^32) (memLimbs s 0x6000 k) r).1, l = 0 := by
  induction k generalizing s r with
  | zero => simp [orQ_zero, memLimbs_zero, divLimbs]
  | succ k ih =>
    let limb := (s.getWord32 (addrOf 0x6000 k)).toNat
    let v := (r * 2^32 + limb) / d
    have fit : v < 2^64 :=
      (Nat.div_le_self _ _).trans_lt ((step_lt_word d r limb bound hr (s.getWord32 _).isLt).trans
        (by decide))
    have test : BitVec.ofNat 64 v = 0#64 ↔ v = 0 := by
      rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]; rfl
    have carry : (divStep d 0x6000 s k r).2 < d := by
      rw [divStep_snd]; exact Nat.mod_lt _ hd
    have later := ih (by omega) (divStep d 0x6000 s k r).1 _ carry
    rw [divStep_fst, memLimbs_set_ne _ _ _ _ (by decide) (by omega) k le_rfl,
      divStep_snd] at later
    rw [orQ_succ, BitVec.or_eq_zero_iff, test, divStep_fst, divStep_snd, later,
      memLimbs_succ, divLimbs, List.forall_mem_cons]

theorem quotient (hd : 0 < d) (bound : d ≤ 2^28) (hk : k ≤ 51)
    (input : value s k = x) (words : WEq t (runDiv d 0x6000 s k 0).1) :
    value t k = x / d ∧ (runDiv d 0x6000 s k 0).2 = x % d ∧
      (orQ d 0x6000 s k 0 = 0#64 ↔ x / d = 0) := by
  have spec := runDiv_spec d 0x6000 hd (by decide) k s 0 hd (by omega)
  have math := val_divLimbs d (2^32) hd (memLimbs s 0x6000 k) 0 hd
  unfold value at input ⊢
  rw [Nat.zero_mul, Nat.zero_add, input] at math
  refine ⟨?_, spec.2.trans math.2, ?_⟩
  · rw [limbs_eq words hk, spec.1, math.1]
  · rw [orQ_zero_iff d hd bound k hk s 0 hd, ← math.1, val_eq_zero _ (by decide)]

end Alias29.U2752.Verifier.FirstDivide
