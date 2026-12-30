import ReaderRoundTop2752
import SignLogHT3WalkRecords2752

/-! The physical fields of the selected HT3 heap. See ReaderRoundCells2752.md. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open SignerLog.HT3Clear (restricted returnedPC silentSim restrictedTrace)
open SignerLog.HT3Walk (liveCall liveBlocks InList Records source_mem listStart listEnd)
open Signer.SaveTop (source ptr)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000

def HeapRows (s : MachineState) (H : Heap) : Prop :=
  ∀ j, 2 ≤ j → j < 824 → ∃ c,
    Node s j (H j).es (if 412 ≤ j then tipLR else joinLR j) c

structure SlotPair (t : MachineState) (H : Heap) (p : Nat × Nat) : Prop where
  left : t.getReg .x17 = slotAt 2 p.1
  right : t.getReg .x18 = slotAt 3 p.2
  rows : ∃ s, t.mem = s.mem ∧ HeapRows s H

variable {s t : MachineState} {H : Heap} {p : Nat × Nat}

theorem HeapRows.first {x : Half} (l : Rep s rootShapes.1 x.l)
    (r : Rep s rootShapes.2 x.r) : HeapRows s (retryHeap x) := by
  have d := descending_start (x := x) l r
  intro j lo hi
  have b := (d.pending j lo (by omega)).2
  split
  · exact ⟨_,b.tip (by assumption)⟩
  · exact ⟨_,(b.join (by omega)).1⟩

theorem HeapRows.last (a : FinishedFrames s H 1) : HeapRows s H :=
  fun j lo hi => ⟨_,(a j lo hi).kid.node⟩

theorem HeapRows.shared (a : HeapRows s H) (b : HeapRows t H)
    {j : Nat} (lo : 2 ≤ j) (hi : j < 824) {w : Word} (mem : InList s j w) :
    s.getMem w = t.getMem w ∧ s.getMem (w+8) = t.getMem (w+8) ∧
    ∀ i : Nat, i < 2 → ptr (s.getMem (w+16)) i = ptr (t.getMem (w+16)) i := by
  obtain ⟨_,l⟩ := a j lo hi
  obtain ⟨_,r⟩ := b j lo hi
  have addr : frameAt j 0 = SignerLog.HT3Walk.frame j := by
    change SignerLog.HT3Walk.frame j + 0 = _
    exact BitVec.add_zero _
  have first := l.start
  have last := l.finish
  unfold startOf at first
  unfold endOf at last
  rw [addr] at first last
  obtain ⟨i,eq,room⟩ := mem
  change listStart s j = _ at first
  change listEnd s j = _ at last
  have valid : i < (H j).es.length := by omega
  have pos : w = slotAt j i := by
    rw [first] at eq
    unfold slotAt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,← eq,Nat.mod_eq_of_lt w.isLt]
  subst w
  have x := l.slots i valid
  have y := r.slots i valid
  refine ⟨x.lo.trans y.lo.symm,x.hi.trans y.hi.symm,?_⟩
  intro k hk
  unfold ptr
  congr 1
  apply BitVec.eq_of_toNat_eq
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact x.left.trans y.left.symm
  · exact x.right.trans y.right.symm

theorem SlotPair.sources (a : SlotPair s H p) (b : SlotPair t H p)
    (records : Records s) (left : InList s 2 (s.getReg .x17))
    (right : InList s 3 (s.getReg .x18)) :
    ∀ j, 2 ≤ j → j < 824 → source s j = source t j ∧
      s.getMem (source s j) = t.getMem (source t j) ∧
      s.getMem (source s j + 8) = t.getMem (source t j + 8) := by
  obtain ⟨u,sm,us⟩ := a.rows
  obtain ⟨v,tm,vs⟩ := b.rows
  have cells (j : Nat) (lo : 2 ≤ j) (hi : j < 824) :
      s.getMem (source s j) = t.getMem (source s j) ∧
      s.getMem (source s j+8) = t.getMem (source s j+8) ∧
      ∀ i : Nat, i < 2 → ptr (s.getMem (source s j+16)) i = ptr (t.getMem (source s j+16)) i := by
    have valid : InList u j (source s j) := by
      simpa only [InList,listStart,listEnd,MachineState.getMem,sm] using
        source_mem records left right j lo hi
    simpa only [MachineState.getMem,sm,tm] using us.shared vs lo hi valid
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro lo hi
    have eq : source s j = source t j := by
      conv => lhs; rw [source]
      conv => rhs; rw [source]
      by_cases small : j < 4
      · rw [if_pos small,if_pos small]
        rcases (show j = 2 ∨ j = 3 by omega) with rfl | rfl
        · exact a.left.trans b.left.symm
        · exact a.right.trans b.right.symm
      · rw [if_neg small,if_neg small,← (ih (j/2) (by omega) (by omega) (by omega)).1]
        exact (cells (j/2) (by omega) (by omega)).2.2 _ (by omega)
    rw [← eq]
    exact ⟨rfl,(cells j lo hi).1,(cells j lo hi).2.1⟩

#print axioms HeapRows.first
#print axioms HeapRows.last
#print axioms HeapRows.shared
#print axioms SlotPair.sources
end Alias29.U2752.Top.Mem
