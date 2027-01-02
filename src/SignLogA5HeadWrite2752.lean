import SignLogA5HeadRoom2752

/-! Keep both stopped executions of the indexed append up to the END update.
See SignLogA5HeadWrite2752.md. -/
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

theorem headWriteDry (h : Hash) (p : Place) (heads : HeadRoom s) (frames : PairedInventory d c s t) (child : j = 2 ∨ j = 3)
    (l : AtAppend d c s j k) (r : AtAppend d c t j k)
    (low : t.getReg .x13 = s.getReg .x13) (high : t.getReg .x15 = s.getReg .x15)
    (same : headPtr t j = headPtr s j) (room : endAt s j < limitAt s j)
    (table : Buckets s t (cells (headPtr s j)) items ends)
    (used : ∀ i, ∀ x ∈ items i, ∃ m, m < c j ∧ x = record s j m) :
    ∃ u v, OwnerWalk h p s t u v 2568 ∧ (∃ i, Dry h s u i ∧ i ≤ 2568) ∧ HeapOnly s u ∧ HeapOnly t v ∧
      Appended (Alias29.U2752.LogHeads.Append.loaded (appending d s)) (Alias29.U2752.LogHeads.Append.loaded (appending d t)) u v (ends k) (items k) ∧
      (Accept s (items k) 256 → u.pc = d.seek+576 ∧
        Buckets u v (cells (headPtr s j))
          (fun i => if i = k then items k ++ [s.getReg .x8] else items i)
          (fun i => if i = k then s.getReg .x8+28 else ends i)) ∧
      (¬ Accept s (items k) 256 → u.pc = d.miss ∧ Buckets u v (cells (headPtr s j)) items ends) := by
  have a := at_candidates frames child l r low high (used k)
  have right := table.right k
  rw [← same] at right
  obtain ⟨u,v,i,m,left,right,li,mr,out,yes,no⟩ := both_appends l.pc r.pc
    (l.indexed frames.left child (table.left k)) (r.indexed frames.right child right) a
  let x := Alias29.U2752.LogHeads.Append.loaded (appending d s)
  let y := Alias29.U2752.LogHeads.Append.loaded (appending d t)
  have b : Buckets x y (cells (headPtr x j)) items ends :=
    ⟨fun i => (table.left i).keep (t := x) rfl,
      fun i => (table.right i).keep (t := y) rfl,table.apart⟩
  have next : Candidates x y (items k) := ⟨a.link,a.address,a.low,a.high,a.labels⟩
  have inv : Inventory d x c := frames.left.kept rfl
  have size : 1 < d.count := by cases d <;> decide
  have occupied : ∀ z ∈ items k, PathWire.Occupied d c s z := by
    intro z hz
    obtain ⟨r,lt,eq⟩ := used k z hz
    exact ⟨j,r,by omega,by omega,lt,eq⟩
  have addr := heads.link frames.left child (table.left k) occupied
  have stores : HeapOnly s u ∧ HeapOnly t v := by
    by_cases ok : Accept s (items k) 256
    · obtain ⟨w,lu,rv⟩ := out.saved ok
      exact ⟨HeapOnly.store (w := w) addr lu,HeapOnly.store (w := w) addr rv⟩
    · obtain ⟨lu,rv⟩ := out.miss ok
      exact ⟨fun q _ => congrFun lu q,fun q _ => congrFun rv q⟩
  have outside : ¬ Direct.inside Issue.OwnerExit.windows u.pc := by
    by_cases ok : Accept s (items k) 256
    · rw [yes ok]; cases d <;> decide
    · rw [no ok]; cases d <;> decide
  have walk := OwnerWalk.ordinary h p stores.1.stable stores.2.stable
    left right li mr outside out.pc
  have dry := drySteps (Issue.OwnerExit.stopped h left outside) left
  refine ⟨u,v,walk,⟨i,dry,li⟩,stores.1,stores.2,out,?_,?_⟩
  · intro ok
    exact ⟨yes ok,b.accepted (inv.cells j (by omega) (by omega)) room used l.addr l.zero r.zero
      next out ok⟩
  · intro bad
    exact ⟨no bad,b.miss out bad⟩

theorem headWrite (h : Hash) (p : Place) (heads : HeadRoom s) (frames : PairedInventory d c s t) (child : j = 2 ∨ j = 3)
    (l : AtAppend d c s j k) (r : AtAppend d c t j k)
    (low : t.getReg .x13 = s.getReg .x13) (high : t.getReg .x15 = s.getReg .x15)
    (same : headPtr t j = headPtr s j) (room : endAt s j < limitAt s j)
    (table : Buckets s t (cells (headPtr s j)) items ends)
    (used : ∀ i, ∀ x ∈ items i, ∃ m, m < c j ∧ x = record s j m) :
    ∃ u v, OwnerWalk h p s t u v 2568 ∧ HeapOnly s u ∧ HeapOnly t v ∧
      Appended (Alias29.U2752.LogHeads.Append.loaded (appending d s)) (Alias29.U2752.LogHeads.Append.loaded (appending d t)) u v (ends k) (items k) ∧
      (Accept s (items k) 256 → u.pc = d.seek+576 ∧
        Buckets u v (cells (headPtr s j))
          (fun i => if i = k then items k ++ [s.getReg .x8] else items i)
          (fun i => if i = k then s.getReg .x8+28 else ends i)) ∧
      (¬ Accept s (items k) 256 → u.pc = d.miss ∧ Buckets u v (cells (headPtr s j)) items ends) := by
  obtain ⟨u,v,walk,_,rest⟩ := headWriteDry h p heads frames child l r low high same room table used
  exact ⟨u,v,walk,rest⟩

#print axioms headWrite
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
