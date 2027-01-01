import SignLogA5OwnerSpacing2752

/-! Updating a child bucket preserves the opposite table.
See SignLogA5OwnerSpacing2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Heap (Inventory Bounds beginAt endAt limitAt headPtr)
open Stores.Owner.LogRows
open Stores.Owner.Lazy (record)
open Alias29.U2752.LogHeads (cells cell)
open Alias29.U2752.LogHeads.Append (Chain loaded)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {s t u v : MachineState} {d : Height} {j k n i : ℕ}
  {q : Word} {xs : List Word} {a : Fin 128} {c : ℕ → ℕ}

theorem recordRange (b : Bounds d s j n) (lt : i < n) :
    beginAt s j ≤ (record s j i).toNat ∧ (record s j i).toNat + 32 ≤ limitAt s j := by
  have eq : (record s j i).toNat = beginAt s j + 32*i := (b.records le_rfl).addr lt.le
  have stop := b.size
  have count := b.count
  omega

theorem pendingRange (b : Bounds d s j n) (room : endAt s j < limitAt s j) :
    beginAt s j ≤ (record s j n).toNat ∧ (record s j n).toNat + 32 ≤ limitAt s j := by
  have eq : (record s j n).toNat = beginAt s j + 32*n := (b.records le_rfl).addr le_rfl
  have stop := b.room room
  have count := b.count
  omega

def InTable (s : MachineState) (j : ℕ) (q : Word) : Prop :=
  beginAt s j ≤ q.toNat ∧ q.toNat + 4 ≤ limitAt s j + 512

theorem terminalRange (b : Bounds d s j n)
    (chain : Chain s (cells (headPtr s j) a) xs q)
    (used : ∀ x ∈ xs, ∃ m, m < n ∧ x = record s j m) : InTable s j q := by
  have hi := b.high
  have count := b.count
  have stop := b.size
  unfold InTable
  rcases chain_end chain with rfl|⟨x,hx,rfl⟩
  · have pos : (headPtr s j).toNat = limitAt s j := rfl
    rw [cells,cell,BitVec.toNat_add,pos,bv_ofNat_toNat_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · obtain ⟨m,lt,rfl⟩ := used x hx
    obtain ⟨lo,top⟩ := recordRange b lt
    have off : (28 : Word).toNat = 28 := rfl
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega

theorem Spacing.terminals {p : Word} (f : Spacing d s) (left : j = 2 ∨ j = 3)
    (right : k = 2 ∨ k = 3) (ne : j ≠ k) (x : InTable s j p) (y : InTable s k q) : p ≠ q := by
  have size : 1 < d.count := by cases d <;> decide
  have l := f.indexed j left
  have r := f.indexed k right
  rintro rfl
  unfold InTable at x y
  rcases lt_or_gt_of_ne ne with lt|gt
  · have := f.ordered j k (by omega) lt (by omega)
    omega
  · have := f.ordered k j (by omega) gt (by omega)
    omega

theorem Spacing.opposite {items : Fin 128 → List Word} {ends : Fin 128 → Word}
    (f : Spacing d s) (inv : Inventory d s c)
    (left : j = 2 ∨ j = 3) (right : k = 2 ∨ k = 3) (ne : j ≠ k)
    (l : Chain s (cells (headPtr s j) a) xs q) (r : Chain t (cells (headPtr s j) a) xs q)
    (live : ∀ x ∈ xs, ∃ m, m < c j ∧ x = record s j m)
    (b : Buckets s t (cells (headPtr s k)) items ends)
    (used : ∀ i, ∀ x ∈ items i, ∃ m, m < c k ∧ x = record s k m)
    (out : Appended (Alias29.U2752.LogHeads.Append.loaded (appending d s)) (Alias29.U2752.LogHeads.Append.loaded (appending d t)) u v q xs) :
    Buckets u v (cells (headPtr s k)) items ends := by
  have size : 1 < d.count := by cases d <;> decide
  have active := terminalRange (inv.cells j (by omega) (by omega)) l live
  have both (i : Fin 128) := out.other
    (l.keep (t := Alias29.U2752.LogHeads.Append.loaded (appending d s)) rfl) (r.keep (t := Alias29.U2752.LogHeads.Append.loaded (appending d t)) rfl)
    ((b.left i).keep (t := Alias29.U2752.LogHeads.Append.loaded (appending d s)) rfl)
    ((b.right i).keep (t := Alias29.U2752.LogHeads.Append.loaded (appending d t)) rfl)
    (f.terminals left right ne active
      (terminalRange (inv.cells k (by omega) (by omega)) (b.left i) (used i)))
  exact ⟨fun i => (both i).1,fun i => (both i).2,b.apart⟩

#print axioms recordRange
#print axioms pendingRange
#print axioms terminalRange
#print axioms Spacing.terminals
#print axioms Spacing.opposite
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
