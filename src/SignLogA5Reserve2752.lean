import SignLogA5RootStart2752

/-! See SignLogA5Reserve2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}


namespace Reserve
variable {f g c : ℕ → ℕ} {m d : ℕ}

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total f k + f (k+1)

theorem totalEq (eq : ∀ i, 1 ≤ i → i ≤ n → g i = f i) : total g n = total f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,eq _ (by omega) le_rfl,ih (fun i lo hi => eq i lo (by omega))]

theorem totalChange (lo : 1 ≤ j) (hi : j ≤ n)
    (eq : ∀ i, 1 ≤ i → i ≤ n → i ≠ j → g i = f i) :
    total g n + f j = total f n + g j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total,total]
    by_cases here : n+1 = j
    · subst j
      have pre : total g n = total f n :=
        totalEq (fun i a b => eq i a (by omega) (by omega))
      omega
    · have pre := ih (by omega) (fun i a b => eq i a (by omega))
      rw [eq _ (by omega) le_rfl here]
      omega

def charge (i z : ℕ) := if i < 4 then 3400*z else 700*z+6*(z*z)
def price (i z : ℕ) := if i < 4 then 3400 else 706+12*z
def capacity (s : MachineState) (i : ℕ) := (limitAt s i - beginAt s i)/32
def unused (s : MachineState) (c : ℕ → ℕ) (i : ℕ) := charge i (capacity s i) - charge i (c i)
def funds (h : Height) (s : MachineState) (c : ℕ → ℕ) := total (unused s c) (2*h.count-1)

theorem chargeStep (i z : ℕ) : charge i (z+1) = charge i z + price i z := by
  unfold charge price
  split
  · omega
  · rw [Nat.add_mul,Nat.mul_add z z 1,Nat.one_mul,Nat.mul_one]
    omega

theorem chargeMono (i : ℕ) (le : k ≤ n) : charge i k ≤ charge i n := by
  unfold charge
  have := Nat.mul_le_mul le le
  split <;> omega

theorem available (inv : Inventory h s c) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (room : endAt s j < limitAt s j) : c j + 1 ≤ capacity s j := by
  have b := inv.cells j lo hi
  have := b.count
  have := b.room room
  unfold capacity
  omega

theorem capKeep (a : Update s u j m) (hi : i < 128) : capacity u i = capacity s i := by
  have lim : limitAt u i = limitAt s i := congrArg BitVec.toNat (a.field hi 8 (.inl rfl))
  rw [capacity,capacity,lim,beginAt,beginAt,a.first hi]

theorem fundsSame (a : Update s u j m) (h : Height) (c : ℕ → ℕ) : funds h u c = funds h s c := by
  have := width h
  apply totalEq
  intro i lo hi
  rw [unused,unused,capKeep a (by omega)]

theorem fundsDebit (inv : Inventory h s c) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (room : endAt s j < limitAt s j) (a : Update s u j 1) :
    funds h u (bump c j 1) + price j (c j) = funds h s c := by
  rw [fundsSame a]
  have delta : unused s (bump c j 1) j + price j (c j) = unused s c j := by
    have amount := chargeMono j (available inv lo hi room)
    rw [chargeStep] at amount
    rw [unused,unused,bump,if_pos rfl,chargeStep]
    omega
  have step := totalChange (g := unused s (bump c j 1)) (f := unused s c)
    (n := 2*h.count-1) lo (by omega) (by intro i _ _ ne; rw [unused,unused,bump,if_neg ne])
  unfold funds
  omega

/-- Each unproduced inventory entry can pay for one compression block. -/
def slotCredit (h : Height) (s : MachineState) (c : ℕ → ℕ) :=
  total (fun i => capacity s i - c i) (2*h.count-1)

theorem slotCredit_same (a : Update s u j m) (h : Height) (c : ℕ → ℕ) :
    slotCredit h u c = slotCredit h s c := by
  have := width h
  apply totalEq
  intro i lo hi
  rw [capKeep a (by omega)]

theorem slotCredit_debit (inv : Inventory h s c) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (room : endAt s j < limitAt s j) (a : Update s u j 1) :
    slotCredit h u (bump c j 1) + 1 = slotCredit h s c := by
  rw [slotCredit_same a]
  have free := available inv lo hi room
  have one : capacity s j - bump c j 1 j + 1 = capacity s j - c j := by
    rw [bump,if_pos rfl]
    omega
  have sum := totalChange (g := fun i => capacity s i - bump c j 1 i)
    (f := fun i => capacity s i - c i) (n := 2*h.count-1) lo (by omega)
    (by intro i _ _ ne; rw [bump,if_neg ne])
  unfold slotCredit
  omega

theorem slotCredit_pos (inv : Inventory h s c) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (room : endAt s j < limitAt s j) : 1 ≤ slotCredit h s c := by
  have step := available inv lo hi room
  have one : capacity s j - c j ≥ 1 := by omega
  have sum := totalChange (g := fun i => if i = j then 0 else capacity s i - c i)
    (f := fun i => capacity s i - c i) (n := 2*h.count-1) lo (by omega)
    (by intro i _ _ ne; rw [if_neg ne])
  rw [if_pos rfl,Nat.add_zero] at sum
  unfold slotCredit
  omega

#print axioms totalEq
#print axioms totalChange
#print axioms chargeStep
#print axioms chargeMono
#print axioms available
#print axioms capKeep
#print axioms fundsSame
#print axioms fundsDebit
end Reserve
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
