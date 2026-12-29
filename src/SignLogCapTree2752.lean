import SignLogCapTrail2752
import SignLogHeapRead2752
import SignLogCapBudget2752
import TopSeekPartner

/-! See docs/reduction/SignLogCapSearch2752.md. The frame view of the
capped search: record counts, demand counters and saved cursors read
from the frame words, the invariant of a seek and the potential that
pays for the search. Generic in the layer. -/
namespace Alias29.U2752.LogCap.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Attached (Layer)
open LowerFrames (addr count choose w)
open LogHeap (lists capacity modulus limit)
open TopSeek (word)
set_option autoImplicit false

variable (l : Layer)

/-! ### Arithmetic of the partner and twin tests -/

/-- Partner tests at demand σ: the newest record of child σ%2 has index
σ/2 and meets the first σ/2 + σ%2 records of its sibling. -/
def range (σ : Nat) := σ / 2 + σ % 2

/-- Partner tests of all demands before σ. -/
def before : Nat → Nat
  | 0 => 0
  | σ+1 => before σ + range σ

theorem before_double (c : Nat) : before (2*c) = c*c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    show before (2*c) + range (2*c) + range (2*c+1) = _
    rw [ih]
    unfold range
    rw [show 2*c/2 = c by omega, show (2*c+1)/2 = c by omega, show 2*c%2 = 0 by omega,
      show (2*c+1)%2 = 1 by omega, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega

theorem before_mono {m n : Nat} (h : m ≤ n) : before m ≤ before n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- Twin tests run by the first n records of a frame. -/
def twins : Nat → Nat
  | 0 => 0
  | n+1 => twins n + n

theorem twins_double (n : Nat) : 2 * twins n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show 2 * (twins n + n) = (n+1) * n
    rw [Nat.mul_add, ih, Nat.add_mul, Nat.one_mul]
    rcases n with _ | n
    · rfl
    · rw [show n+1-1 = n by omega, Nat.mul_add (n+1), Nat.mul_one]
      omega

theorem twins_mono {m n : Nat} (h : m ≤ n) : twins m ≤ twins n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

/-! ### The frame view -/

/-- The record slot i of frame j. -/
def slot (j i : Nat) : Word := lists l j + w (32*i)

/-- Records of frame j: END - START over 32. -/
def used (s : MachineState) (j : Nat) : Nat :=
  ((word s (addr j) 4).toNat - (lists l j).toNat) / 32

def demand (s : MachineState) (j : Nat) : Nat := (word s (addr j) 24).toNat
def cursor (s : MachineState) (j : Nat) : Word := word s (addr j) 28

def free (s : MachineState) (j : Nat) : Nat := capacity l j - used l s j

/-- Internal frames: those with children. -/
def Internal (j : Nat) : Prop := 1 ≤ j ∧ 2*j+1 < count l

/-- Partner tests already run at the current demand of an internal
nonroot frame: the saved cursor is one past the last matched partner. -/
def done (s : MachineState) (q : Nat) : Nat :=
  if cursor s q = 0 then 0
  else ((cursor s q).toNat - (lists l (2*q + (1 - demand s q % 2))).toNat) / 32

/-! ### The potential -/

/-- Ordinary cycles charged per record, and per retried offer. -/
abbrev linear := SignerLog.Scan.Offers.linear
abbrev resume := SignerLog.Scan.Offers.resumeCost

def frames (f : Nat → Nat) : Nat := ((List.range' 2 (count l - 2)).map f).sum

/-- Partner tests left below internal nonroot frame q. -/
def partners (s : MachineState) (q : Nat) : Nat :=
  if 2 ≤ q ∧ 2*q+1 < count l then
    capacity l (2*q) * capacity l (2*q) - before (demand s q) - done l s q
  else 0

/-- Twin tests left in a frame below the root children. -/
def twinsLeft (s : MachineState) (j : Nat) : Nat :=
  if 4 ≤ j then twins (capacity l j) - twins (used l s j) else 0

/-- Append walks left in a root child. -/
def appends (s : MachineState) (j : Nat) : Nat :=
  if j < 4 then 2560 * free l s j else 0

def slots (s : MachineState) : Nat := (Signer.Scan.Stores.UpperOffer.count s).toNat

/-- Ordinary cycles the rest of the search may need. -/
def ordinary (s : MachineState) : Nat :=
  frames l (fun j => linear * free l s j + 4 * partners l s j + 7 * twinsLeft l s j +
    appends l s j) + resume * slots s

/-- Hash blocks the rest of the search may need: two per record. -/
def blocks (s : MachineState) : Nat := frames l (fun j => 2 * free l s j)

end Alias29.U2752.LogCap.Tree
