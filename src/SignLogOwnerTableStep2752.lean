import SignLogOwnerBucketInsert2752
import SignLogOwnerCallCharge2752
namespace Alias29.U2752.SignerLog.Scan.TargetStages
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Lazy (record)
open Stores.Owner.Heap (headPtr PairedInventory Inventory)
open Stores.Owner.LogRows
open Alias29.U2752.LogHeads (cells)
open Alias29.U2752.LogHeads.Append (Chain pointer loaded)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t : MachineState} {d : Height} {c : Nat → Nat} {j : Nat}
  {k : Fin 128} {xs : List Word} {q : Word}

structure AtAppend (d : Height) (c : Nat → Nat) (s : MachineState) (j : Nat) (k : Fin 128) : Prop where
  pc : s.pc = d.seek+528
  frame : s.getReg .x4 = framePtr j
  root : s.getReg .x6 = framePtr 1
  index : s.getReg .x16 = BitVec.ofNat 64 k.val
  addr : s.getReg .x8 = record s j (c j)
  zero : pointer s (s.getReg .x8+28) = 0

theorem AtAppend.indexed (a : AtAppend d c s j k) (inv : Inventory d s c)
    (child : j = 2 ∨ j = 3) (chain : Chain s (cells (headPtr s j) k) xs q) :
    Indexed (appending d s) xs q := by
  have size : 1 < d.count := by cases d <;> decide
  have next : Inventory d (appending d s) c := inv.kept rfl
  exact index_at (k := k) (next.cells j (by omega) (by omega)) child rfl
    a.frame a.root a.index (chain.keep (t := appending d s) rfl)

theorem at_candidates (frames : PairedInventory d c s t) (child : j = 2 ∨ j = 3)
    (l : AtAppend d c s j k) (r : AtAppend d c t j k)
    (low : t.getReg .x13 = s.getReg .x13) (high : t.getReg .x15 = s.getReg .x15)
    (used : ∀ x ∈ xs, ∃ i, i < c j ∧ x = record s j i) :
    Candidates (appending d s) (appending d t) xs := by
  have size : 1 < d.count := by cases d <;> decide
  have lo : 1 ≤ j := by omega
  have hi : j < 2*d.count := by omega
  have addr := r.addr.trans ((frames.address lo hi (c j)).trans l.addr.symm)
  refine ⟨rfl,addr,low,high,?_⟩
  intro x hx
  obtain ⟨i,lt,eq⟩ := used x hx
  exact frames.live.label x ⟨j,i,lo,hi,lt,eq⟩
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Lazy (record)
open Stores.Owner.Heap (headPtr PairedInventory Inventory endAt limitAt)
open Stores.Owner.LogRows
open Alias29.U2752.LogHeads (cells)
open Alias29.U2752.LogHeads.Append (Accept loaded)
open RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

variable {s t : MachineState} {d : Height} {c : Nat → Nat} {j : Nat}
  {k : Fin 128} {items : Fin 128 → List Word} {ends : Fin 128 → Word}

theorem table_step (h : Hash) (frames : PairedInventory d c s t) (child : j = 2 ∨ j = 3)
    (l : AtAppend d c s j k) (r : AtAppend d c t j k)
    (low : t.getReg .x13 = s.getReg .x13) (high : t.getReg .x15 = s.getReg .x15)
    (same : headPtr t j = headPtr s j) (room : endAt s j < limitAt s j)
    (table : Buckets s t (cells (headPtr s j)) items ends)
    (used : ∀ i, ∀ x ∈ items i, ∃ m, m < c j ∧ x = record s j m) :
    ∃ u v, Charge h s u 0 2568 ∧ Charge h t v 0 2568 ∧
      Appended (Alias29.U2752.LogHeads.Append.loaded (appending d s)) (Alias29.U2752.LogHeads.Append.loaded (appending d t)) u v (ends k) (items k) ∧
      (Accept s (items k) 256 → u.pc = d.seek+576 ∧
        Buckets u v (cells (headPtr s j))
          (fun i => if i = k then items k ++ [s.getReg .x8] else items i)
          (fun i => if i = k then s.getReg .x8+28 else ends i)) ∧
      (¬ Accept s (items k) 256 → u.pc = d.miss ∧ Buckets u v (cells (headPtr s j)) items ends) := by
  have a := at_candidates frames child l r low high (used k)
  have right := table.right k
  rw [← same] at right
  obtain ⟨u,v,left,right,out,yes,no⟩ := charge_appends h l.pc r.pc
    (l.indexed frames.left child (table.left k)) (r.indexed frames.right child right) a
  let x := Alias29.U2752.LogHeads.Append.loaded (appending d s)
  let y := Alias29.U2752.LogHeads.Append.loaded (appending d t)
  have b : Buckets x y (cells (headPtr x j)) items ends :=
    ⟨fun i => (table.left i).keep (t := x) rfl,
      fun i => (table.right i).keep (t := y) rfl,table.apart⟩
  have next : Candidates x y (items k) := ⟨a.link,a.address,a.low,a.high,a.labels⟩
  have inv : Inventory d x c := frames.left.kept rfl
  have size : 1 < d.count := by cases d <;> decide
  refine ⟨u,v,left,right,out,?_,?_⟩
  · intro ok
    exact ⟨yes ok,b.accepted (inv.cells j (by omega) (by omega)) room used l.addr l.zero r.zero
      next out ok⟩
  · intro bad
    exact ⟨no bad,b.miss out bad⟩
end
end Alias29.U2752.SignerLog.Scan.TargetStages
