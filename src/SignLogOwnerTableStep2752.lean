import SignLogOwnerAtAppend2752

/-! A charged paired table update before the caller advances END.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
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

#print axioms table_step
end Alias29.U2752.SignerLog.Scan.TargetStages
