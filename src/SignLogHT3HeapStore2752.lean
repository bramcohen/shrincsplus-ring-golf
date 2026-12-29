import SignLogHT3HeapIndex2752
import SignLogHT3WalkRecords2752

/-! See SignLogHT3HeapReturn2752 and SignLogHT3HeapCost2752. -/
namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open HT3.Frames (addr lists capacity)
open SignerLog.HT3Walk (InList Lists Records listStart listEnd frame)
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {s : MachineState} {H : Heap} {j c i : Nat} {es : List Ent}
  {lr : Nat → Ent → Nat × Nat} {p : Word}

def Store (s : MachineState) (H : Heap) :=
  ∀ j, 2 ≤ j → j < 824 → ∃ c, c ≤ 2 * capacity j ∧
    Node s j (H j).es (if 412 ≤ j then tipLR else joinLR j) c

theorem store_initial (d : Descending s H H 823) : Store s H := by
  intro j lo hi
  have before := (d.pending j lo (by omega)).2
  split
  next tip => exact ⟨5,by rw [cap_tip tip]; decide,before.tip tip⟩
  next join =>
    have e : capacity j = capAt j := by rw [capacity,if_neg (by omega)]; rfl
    exact ⟨capAt j,by omega,(before.join (by omega)).1⟩

theorem store_final (d : FinishedFrames s H 1) : Store s H := by
  intro j lo hi
  have kid := (d j (by omega) hi).kid
  exact ⟨_,kid.cap,kid.node⟩

private theorem endpoints (v : Node s j es lr c) :
    listStart s j = (lists j).toNat ∧ listEnd s j = (lists j).toNat + 32 * es.length := by
  have eq : frameAt j 0 = frame j := BitVec.add_zero (addr j)
  have a := v.start
  have b := v.finish
  rw [startOf,eq] at a
  rw [endOf,eq] at b
  exact ⟨a,b⟩

theorem store_lists (st : Store s H) : Lists s := by
  intro j lo hi
  obtain ⟨c,hc,v⟩ := st j lo hi
  obtain ⟨a,b⟩ := endpoints v
  obtain ⟨al,_,_,_,low⟩ := out_facts j hi
  have cap := v.bound
  have wide := wideL j hi
  rw [a,b]
  exact ⟨by omega,al,by unfold MEMORY_BYTES; omega⟩

theorem slot_in (v : Node s j es lr c) (hi : j < 824) (hc : c ≤ 2 * capacity j)
    (ix : i < es.length) : InList s j (slotAt j i) := by
  obtain ⟨a,b⟩ := endpoints v
  have size := v.bound
  have wide := wideL j hi
  refine ⟨i,?_,?_⟩
  · rw [a]
    exact TopBatch.small (by omega)
  · rw [a,b]; omega

private theorem slot_of (v : Node s j es lr c) (ptr : InList s j p) :
    ∃ i, i < es.length ∧ p = slotAt j i := by
  obtain ⟨a,b⟩ := endpoints v
  obtain ⟨i,eq,room⟩ := ptr
  rw [a,b] at room
  rw [a] at eq
  refine ⟨i,by omega,?_⟩
  rw [slotAt,← eq,BitVec.ofNat_toNat,BitVec.setWidth_eq]

private theorem link_word {x : Word} {k : Nat} (eq : half s p k = x.toNat) :
    Signer.SaveTop.ptr (s.getMem p) k = x := by
  apply BitVec.eq_of_toNat_eq
  rw [Signer.SaveTop.ptr,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)]
  exact eq

theorem store_records (st : Store s H) (links : Links H) : Records s := by
  intro j lo hi p ptr b hb
  obtain ⟨c,_,v⟩ := st j lo (by omega)
  rw [if_neg (by omega)] at v
  obtain ⟨i,ix,rfl⟩ := slot_of v ptr
  have ok := links j lo hi _ (List.getElem_mem ix)
  have recd := v.slots i ix
  obtain ⟨k,cap,child⟩ := st (2*j+b) (by omega) (by omega)
  rcases show b = 0 ∨ b = 1 by omega with rfl|rfl
  · rw [link_word (x := slotAt (2*j) ((H j).es[i]).li) recd.left]
    exact slot_in child (by omega) cap ok.1
  · rw [link_word (x := slotAt (2*j+1) ((H j).es[i]).ri) recd.right]
    exact slot_in child (by omega) cap ok.2

#print axioms store_initial
#print axioms store_final
#print axioms store_lists
#print axioms slot_in
#print axioms store_records
end Alias29.U2752.Top.Mem.SignerHeap
