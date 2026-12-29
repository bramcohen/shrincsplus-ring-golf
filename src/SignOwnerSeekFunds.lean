import SignOwnerHeapVisit

/-! The remaining allowances for the owner lists. A leaf insertion can
spend up to 49 blocks. A matched pair spends one. Count only the space
from each current END up to its actual LIMIT. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word Span loc Kept)
open Uniform2752.JoinLabel (divisor)
open Lazy (frame_nat frame_span)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {h : Height} {s t u : MachineState} {i j k n m r cap : Nat} {c : Nat → Nat}
variable {d e : Nat → Nat} {q : Hash} {v w : MachineState} {a b : Nat}
open Lazy (source peer count)
open Attached.Route (WalkFrame OwnerInputs)

def rate (h : Height) (j : Nat) := if j < h.count then 1 else 49

def slots (s : MachineState) (j : Nat) := (limitAt s j - endAt s j) / 32

def funds (h : Height) (s : MachineState) : Nat → Nat
  | 0 => 0
  | i+1 => funds h s i + rate h (i+1) * slots s (i+1)

def remaining (h : Height) (s : MachineState) := funds h s (2*h.count-1)

theorem kept (h : Height) (f : Kept s t) : remaining h t = remaining h s := by
  have eq (i : Nat) : slots t i = slots s i := by
    unfold slots endAt limitAt
    simp only [word,MachineState.getMem,f.mem]
  unfold remaining
  generalize 2*h.count-1 = k
  induction k with
  | zero => rfl
  | succ k ih => rw [funds,funds,eq,ih]

theorem changed (h : Height) (f : Lazy.Change s t j) (lt : j < 128) :
    remaining h t = remaining h s := by
  have same (i : Nat) (hi : i < 128) (off : Word) (le : off.toNat ≤ 8) :
      t.getMem (framePtr i+off) = s.getMem (framePtr i+off) := by
    apply f.mem
    intro eq
    have p := frame_nat hi
    have r := frame_nat lt
    have off' : (24:Word).toNat = 24 := rfl
    have z := congrArg BitVec.toNat eq
    rw [BitVec.toNat_add_of_lt (by omega),BitVec.toNat_add_of_lt (by omega)] at z
    omega
  have eq (i : Nat) (hi : i < 128) : slots t i = slots s i := by
    unfold slots endAt limitAt
    rw [word,word,same i hi _ (by decide),same i hi _ (by decide)]
    rfl
  have hi : 2*h.count-1 < 128 := by have := width h; omega
  unfold remaining
  generalize 2*h.count-1 = k at hi ⊢
  induction k with
  | zero => rfl
  | succ k ih => rw [funds,funds,eq _ hi,ih (by omega)]

theorem charge (h : Height) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (f : Update s t j 1) (room : endAt s j+32 ≤ limitAt s j) :
    remaining h t + rate h j = remaining h s := by
  have limit (i : Nat) (lt : i < 128) : limitAt t i = limitAt s i :=
    congrArg BitVec.toNat (f.field lt 8 (by decide))
  have eq (i : Nat) (lt : i < 128) (ne : i ≠ j) : slots t i = slots s i := by
    rw [slots,slots,limit i lt,f.length lt,if_neg ne,Nat.mul_zero,Nat.add_zero]
  have used : slots t j + 1 = slots s j := by
    rw [slots,slots,limit j f.bound,f.finish]
    omega
  have total (k : Nat) (lt : k < 128) :
      funds h t k + (if j ≤ k then rate h j else 0) = funds h s k := by
    induction k with
    | zero => rw [if_neg (by omega),Nat.add_zero]; rfl
    | succ k ih =>
      have prev := ih (by omega)
      rw [funds,funds]
      by_cases same : k+1 = j
      · subst j
        rw [if_pos le_rfl,← used,Nat.mul_add,Nat.mul_one]
        rw [if_neg (by omega)] at prev
        omega
      · rw [eq _ lt same]
        split at prev <;> split <;> omega
  have := total (2*h.count-1) (by have := width h; omega)
  rw [if_pos (by omega)] at this
  exact this

theorem charge_tip (v : Active h s c) (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (a : Served h q s u t c j) (room : endAt s j < limitAt s j) :
    remaining h t + 49 = remaining h s := by
  have low : 1 ≤ j := by have := width h; omega
  have z := charge h low hi a.update ((v.cells j low hi).room room)
  rw [rate,if_neg (by omega)] at z
  exact z

theorem charge_hit (lo : 1 ≤ j) (hi : j < h.count)
    (a : Appended h q s t c j n k r) :
    remaining h t + 1 = remaining h s := by
  have lt : j < 2*h.count := by omega
  have room := (a.active.cells j lo lt).size
  have same : limitAt t j = limitAt s j :=
    congrArg BitVec.toNat (a.update.field a.update.bound 8 (by decide))
  rw [same,a.update.finish,Nat.mul_one] at room
  have z := charge h lo lt a.update room
  rw [rate,if_pos hi] at z
  exact z

#print axioms charge_tip
#print axioms charge_hit
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
