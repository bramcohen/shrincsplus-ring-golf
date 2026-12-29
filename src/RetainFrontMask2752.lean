import RetainFrontProgram2752

namespace RetainFrontFloor2752
open RetainFrontFields2752 WarmDemand2752
set_option autoImplicit false

def mask : Nat → Nat
  | 0 => 0
  | n+1 => 1 ||| (mask n <<< 4)

theorem mask_bit (n i : Nat) (h : i < n) : (mask n).testBit (4*i) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [mask, Nat.testBit_or]
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.testBit_shiftLeft, show 4*(i+1)-4 = 4*i by omega, ih i (by omega)]
      simp [show 4 ≤ 4*(i+1) by omega]

def span (q d : Nat) := q*(2^d-1) + min q 8 * 2^d

def check (q z d n : Nat) (far : Bool) : Bool :=
  let m := span q d
  let l := WarmCaps2752.start z q d 0 far - 2*m
  let word := support (firstList q d far) n
  decide (0 < l) && ((word >>> index l) &&& mask (m+1)) == 0

theorem clear {w l m i : Nat} (hl : 0 < l) (hi : i ≤ m)
    (hc : ((w >>> index l) &&& mask (m+1)) = 0) : ¬marked w (l+2*i) := by
  have h := congrArg (fun a : Nat => a.testBit (4*i)) hc
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, mask_bit (m+1) i (by omega),
    Bool.and_true, Nat.zero_testBit] at h
  rintro (h0|h1)
  · omega
  rw [show index (l+2*i) = index l + 4*i by unfold index; omega, h] at h1
  contradiction

theorem exclude {q z d n k μ : Nat} {far : Bool} (hc : check q z d n far = true)
    (hk : k ≤ q) (hm : μ ≤ min q 8) :
    ¬live (firstList q d far) n (start q z d k μ far) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  let s := k*(2^d-1) + μ*2^d
  have hs : s ≤ span q d := Nat.add_le_add (Nat.mul_le_mul_right _ hk) (Nat.mul_le_mul_right _ hm)
  have e : start q z d k μ far =
      WarmCaps2752.start z q d 0 far - 2*span q d + 2*(span q d-s) := by
    have hp : 0 < 2^d := Nat.pow_pos (by decide)
    have hl := hc.1
    unfold start WarmCaps2752.start at *
    simp only [Nat.shiftLeft_eq, Nat.pow_succ, Nat.zero_mul, Nat.sub_zero] at *
    rw [show 2*2^d-2 = (2^d-1)*2 by omega, ← Nat.mul_assoc, ← Nat.mul_assoc]
    unfold s at *
    omega
  rw [e]
  exact clear hc.1 (Nat.sub_le _ _) hc.2

end RetainFrontFloor2752
