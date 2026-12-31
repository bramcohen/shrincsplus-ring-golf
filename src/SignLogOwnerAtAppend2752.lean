import SignLogOwnerBucketInsert2752
import SignLogOwnerCallCharge2752

/-! Read both candidate addresses and their indexed chains at the call site.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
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

#print axioms AtAppend.indexed
#print axioms at_candidates
end Alias29.U2752.SignerLog.Scan.TargetStages
