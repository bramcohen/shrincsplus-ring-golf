import SignLogHeadSites2752
import SignLogHeapRead2752

/-! Read the two head arrays from the just-installed frames. -/
namespace Alias29.U2752.LogHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (addr length base count)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

def heads (l : Layer) (j : Nat) := limit l j (lists l j)

variable {s t u : MachineState} {l : Layer} {j : Nat}

theorem layout (h : Heap l (length l) s t) (root : t.getReg .x6 = 0x92040) :
    LogHeads.Layout t (heads l 2) (heads l 3) := by
  have left : LogHeads.field t 0x92040 16 = 0x92080 := by
    change (t.getWord32 (addr 1 + 16)).zeroExtend 64 = _
    rw [(h.readback 1 (by decide) (by cases l <;> decide)).left]
    cases l <;> rfl
  have first : LogHeads.field t 0x92080 8 = heads l 2 := by
    change (t.getWord32 (addr 2 + 8)).zeroExtend 64 = _
    rw [(h.readback 2 (by decide) (by cases l <;> decide)).limit]
    cases l <;> rfl
  have second : LogHeads.field t 0x92080 72 = heads l 3 := by
    change (t.getWord32 (addr 3 + 8)).zeroExtend 64 = _
    rw [(h.readback 3 (by decide) (by cases l <;> decide)).limit]
    cases l <;> rfl
  constructor
  · rw [root]; decide
  · rw [root]; decide
  · rw [root,left]; decide
  · rw [root,left]; decide
  · rw [root,left]; decide
  · rw [root,left]; exact first
  · rw [root,left]; exact second
  · apply LogHeads.valid <;> cases l <;> decide +kernel
  · apply LogHeads.valid <;> cases l <;> decide +kernel

structure Indexed (l : Layer) (s t : MachineState) : Prop where
  cleared : ∃ v, Heap l (length l) s v ∧ LogHeads.Cleared (heads l 2) (heads l 3) 64 v t

theorem Indexed.congr (a : Indexed l s t) (mem : u.mem = t.mem) : Indexed l s u := by
  obtain ⟨v,h,c⟩ := a.cleared
  refine ⟨v,h,?_,?_⟩
  · intro i hi b hb
    simpa only [MachineState.getMem,mem] using c.zero i hi b hb
  · intro b hb
    simpa only [MachineState.getMem,mem] using c.other b hb

theorem Indexed.heap (a : Indexed l s t) :
    ∃ v, Heap l (length l) v t ∧ LogHeads.Cleared (heads l 2) (heads l 3) 64 s v := by
  obtain ⟨u,h,c⟩ := a.cleared
  let memory (b : Word) : Word :=
    if (b.toNat < LowerFrames.base 1 ∨ LowerFrames.base (length l + 1) ≤ b.toNat)
    then t.getMem b else s.getMem b
  let v : MachineState := { s with mem := memory }
  have above (i : Nat) (hi : i < 64) (b : Word)
      (hb : b = LogHeads.slot (heads l 2) i ∨ b = LogHeads.slot (heads l 3) i) :
      LowerFrames.base (length l + 1) ≤ b.toNat := by
    have bound : LowerFrames.base (length l + 1) ≤ 0xb1000 := by cases l <;> decide
    have big (p : Word) (lo : 0xb1000 ≤ p.toNat) (up : p.toNat ≤ 0x300000) :
        LowerFrames.base (length l + 1) ≤ (LogHeads.slot p i).toNat := by
      rw [LogHeads.slot,BitVec.toNat_add,bv_ofNat_toNat_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    rcases hb with rfl | rfl <;> apply big <;> cases l <;> decide +kernel
  refine ⟨v,⟨?_,?_⟩,?_,?_⟩
  · intro b hb
    change t.getMem b = memory b
    unfold memory
    exact (if_pos hb).symm
  · intro i lo hi off ho
    have n := LowerFrames.count_le l
    have len := LowerFrames.length_eq l
    have inside : ¬((addr i + off).toNat < LowerFrames.base 1 ∨
        LowerFrames.base (length l + 1) ≤ (addr i + off).toNat) := by
      rw [BitVec.toNat_add,LowerFrames.addr_nat (by omega)]
      unfold LowerFrames.base
      omega
    have eq : v.getMem (addr i + off) = s.getMem (addr i + off) := if_neg inside
    rw [eq,← h.fieldAt i lo hi off ho]
    exact c.other _ (fun k hk => ⟨fun x => inside (.inr (above k hk _ (.inl x))),
      fun x => inside (.inr (above k hk _ (.inr x)))⟩)
  · intro i hi b hb
    have out : b.toNat < LowerFrames.base 1 ∨ LowerFrames.base (length l + 1) ≤ b.toNat := .inr (above i hi b hb)
    exact (show v.getMem b = t.getMem b from if_pos out).trans (c.zero i hi b hb)
  · intro b hb
    by_cases out : b.toNat < LowerFrames.base 1 ∨ LowerFrames.base (length l + 1) ≤ b.toNat
    · exact (show v.getMem b = t.getMem b from if_pos out).trans ((c.other b hb).trans (h.outside b out))
    · exact if_neg out

theorem Indexed.read (a : Indexed l s t) (j : Nat) (lo : 1 ≤ j) (hi : j < count l) :
    Fields l j t := by
  obtain ⟨_,h,_⟩ := a.heap
  exact h.readback j lo hi

#print axioms Indexed.heap
#print axioms Indexed.read
end Alias29.U2752.LogHeap
