import SignLogBootCaller2752

/-! Recover both root pointers from the occupied output lists. See SignLogBootOccupied2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.HT3.Opening (SelectedCells cells_of_lists OccupiedValues)
open TopBatch (read)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

structure Inventory (s : MachineState) : Prop where
  pool : Pool s
  lists : Lists s
  records : Records s
  values : OccupiedValues s
  extent : ∀ j, 2 ≤ j → j < 824 → listEnd s j ≤ listStart s j + 64 * cap j
  used : ∀ j, 2 ≤ j → j < 824 → read s (node j+52) ≤ read s (node j+56)
  outputs : ∀ j, 2 ≤ j → j < 824 → OutputsAt s j

variable {r s t : MachineState}

theorem Inventory.congr (a : Inventory s) (same : t.mem = s.mem) : Inventory t := by
  have eq (p : Word) : t.getMem p = s.getMem p := by simp only [MachineState.getMem,same]
  have rd := TopBatch.read_congr same
  refine ⟨?_,a.lists.congr same,a.records.congr same,?_,?_,?_,?_⟩
  · intro j lo hi
    simp only [rd]
    exact a.pool j lo hi
  · intro j lo hi p hp
    simp only [InList,listStart,listEnd,eq] at hp
    simp only [eq]
    exact a.values j lo hi p hp
  · intro j lo hi
    simp only [listStart,listEnd,eq]
    exact a.extent j lo hi
  · intro j lo hi
    simp only [rd]
    exact a.used j lo hi
  · intro j lo hi i h
    simp only [rd] at h
    simp only [InList,listStart,listEnd,eq,rd]
    exact a.outputs j lo hi i h

theorem Inventory.selected {h : Hash} (a : Inventory t) (walk : WalkReturn h r t)
    (flag : t.getReg .x10 ≠ 0) : SelectedCells t := by
  have ptr {s : MachineState} {j : Nat} {p : Word} (same : t.mem = s.mem)
      (h : InList s j p) : InList t j p := by
    simp only [InList,listStart,listEnd,MachineState.getMem,same]
    exact h
  suffices pair : InList t 2 (t.getReg .x17) ∧ InList t 3 (t.getReg .x18) from
    cells_of_lists a.lists a.records pair.1 pair.2 a.values
  rcases walk.2.2.2 flag with ⟨v,out,_,_,_,left,right⟩ | ⟨s,m,n,i,j,_,rows,out⟩
  · rw [out.regs .x17 (by decide),out.regs .x18 (by decide)]
    exact ⟨ptr out.mem left,ptr out.mem right⟩
  · have before := a.congr out.mem.symm
    rw [out.x17,out.x18]
    exact ⟨ptr out.mem (rows.1 (before.outputs 2 le_rfl (by decide)) i out.first.left),
      ptr out.mem (rows.2 (before.outputs 3 (by decide) (by decide)) j out.first.right)⟩

#print axioms Inventory.congr
#print axioms Inventory.selected
end Alias29.U2752.SignerLog.HT3Walk

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch (Loaded)
open HT3.Launch.Layout (initialCount walkHeap walkShape)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem childBelow {lo hi : Word} {a : BitVec 256}
    (value : lo.toNat + 2^64 * hi.toNat =
      a.toNat % 2^120 + (a.extractLsb' 128 64).toNat % 131 * 2^120) :
    (Signer.TopTokens.child lo hi).toNat < 131 * 2^120 := by
  rw [Signer.TopTokens.child,BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt,Nat.shiftLeft_eq]
  omega

#print axioms childBelow

theorem initialInventory {s : MachineState} {seed : BitVec 128} {h : Hash} {ra sp : Word}
    (a : Loaded .sign h seed ra sp s) : Inventory s := by
  have shape := walkShape a
  have heap := walkHeap a
  have pool := heap.pool a
  have onlySlot {j : Nat} {p : Word} (lo : 2 ≤ j) (hi : j < 824) (mem : InList s j p) :
      j = 512 ∧ p = 0x4bbb50 := by
    obtain ⟨i,pos,room⟩ := mem
    have stop := heap.finish j lo hi
    unfold initialCount at stop
    split at stop
    · subst j
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,par⟩ := a.trace
      have endEq : listEnd s 512 = 0x4bbb70 := par.finish
      refine ⟨rfl,BitVec.eq_of_toNat_eq ?_⟩
      change p.toNat = 0x4bbb50
      omega
    · omega
  refine ⟨pool,?_,?_,?_,?_,?_,?_⟩
  · intro j lo hi
    have low := shape.listLo j lo hi
    have top := shape.listTop j lo hi
    have stop := heap.finish j lo hi
    have bound := heap.bound j lo hi
    exact ⟨by omega,shape.listAlign j lo hi,by unfold MEMORY_BYTES; omega⟩
  · intro j lo hi p mem
    have eq := (onlySlot lo (by omega) mem).1
    omega
  · intro j lo hi p mem
    obtain ⟨rfl,rfl⟩ := onlySlot lo hi mem
    obtain ⟨_,_,_,_,_,_,_,value,_⟩ := a.readback
    refine ⟨childBelow value,fun _ => ?_⟩
    change (extractWord32 (s.getMem 0x4bbb60) 0).toNat < 5
    rw [a.nonce]
    decide
  · intro j lo hi
    have stop := heap.finish j lo hi
    have bound := heap.bound j lo hi
    omega
  · intro j lo hi
    rw [loaded_used a lo hi,(pool j lo hi).2.2]
    omega
  · intro j lo hi i lt
    rw [loaded_used a lo hi,(pool j lo hi).2.1] at lt
    omega

#print axioms initialInventory
end Alias29.U2752.SignerLog.HT3Walk
