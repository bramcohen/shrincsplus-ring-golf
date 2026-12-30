import SignLogA5ReachStage2752

/-! Charge the physical bucket write. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Lazy (record)
open Stores.Owner.Heap (headPtr PairedInventory Inventory endAt limitAt)
open Stores.Owner.LogRows
open Alias29.U2752.LogHeads (cells)
open Alias29.U2752.LogHeads.Append (Accept loaded)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

variable {s t : MachineState} {d : Height} {c : Nat → Nat} {j : Nat}
  {k : Fin 128} {items : Fin 128 → List Word} {ends : Fin 128 → Word}

theorem physicalHead (h : Hash) (heads : HeadRoom s) (frames : PairedInventory d c s s) (child : j = 2 ∨ j = 3)
    (l : AtAppend d c s j k)
    (room : endAt s j < limitAt s j)
    (table : Buckets s s (cells (headPtr s j)) items ends)
    (used : ∀ i, ∀ x ∈ items i, ∃ m, m < c j ∧ x = record s j m) :
    ∃ u, RowWindow.Charge h s u 0 2568 ∧ HeapOnly s u ∧
      Appended (loaded (appending d s)) (loaded (appending d s)) u u (ends k) (items k) ∧
      (Accept s (items k) 256 → u.pc = d.seek+576 ∧
        Buckets u u (cells (headPtr s j))
          (fun i => if i = k then items k ++ [s.getReg .x8] else items i)
          (fun i => if i = k then s.getReg .x8+28 else ends i)) ∧
      (¬ Accept s (items k) 256 → u.pc = d.miss ∧ Buckets u u (cells (headPtr s j)) items ends) := by
  have a := at_candidates frames child l l rfl rfl (used k)
  obtain ⟨u,v,i,m,left,right,li,mr,both,yes,no⟩ := both_appends l.pc l.pc
    (l.indexed frames.left child (table.left k)) (l.indexed frames.right child (table.right k)) a
  let x := loaded (appending d s)
  have out : Appended x x u u (ends k) (items k) := by
    refine ⟨both.left,both.left,rfl,?_,?_⟩
    · intro ok
      obtain ⟨w,eq,_⟩ := both.saved ok
      exact ⟨w,eq,eq⟩
    · intro bad
      exact ⟨(both.miss bad).1,(both.miss bad).1⟩
  have b : Buckets x x (cells (headPtr x j)) items ends :=
    ⟨fun i => (table.left i).keep (t := x) rfl,
      fun i => (table.right i).keep (t := x) rfl,table.apart⟩
  have next : Candidates x x (items k) := ⟨a.link,a.address,a.low,a.high,a.labels⟩
  have inv : Inventory d x c := frames.left.kept rfl
  have size : 1 < d.count := by cases d <;> decide
  have occupied : ∀ z ∈ items k, PathWire.Occupied d c s z := by
    intro z hz
    obtain ⟨r,lt,eq⟩ := used k z hz
    exact ⟨j,r,by omega,by omega,lt,eq⟩
  have addr := heads.link frames.left child (table.left k) occupied
  have stores : HeapOnly s u ∧ HeapOnly s u := by
    by_cases ok : Accept s (items k) 256
    · obtain ⟨w,lu,rv⟩ := out.saved ok
      exact ⟨HeapOnly.store (w := w) addr lu,HeapOnly.store (w := w) addr rv⟩
    · obtain ⟨lu,rv⟩ := out.miss ok
      exact ⟨fun q _ => congrFun lu q,fun q _ => congrFun rv q⟩
  have outside : ¬ Direct.inside Issue.OwnerExit.windows u.pc := by
    by_cases ok : Accept s (items k) 256
    · rw [yes ok]; cases d <;> decide
    · rw [no ok]; cases d <;> decide
  have walk : RowWindow.Charge h s u 0 i :=
    ⟨fun _ ok => .steps left (.next ok),i,Issue.OwnerExit.stopped h left outside,by omega⟩
  refine ⟨u,walk.weaken li,stores.1,out,?_,?_⟩
  · intro ok
    exact ⟨yes ok,b.accepted (inv.cells j (by omega) (by omega)) room used l.addr l.zero l.zero
      next out ok⟩
  · intro bad
    exact ⟨no bad,b.miss out bad⟩

#print axioms physicalHead
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
