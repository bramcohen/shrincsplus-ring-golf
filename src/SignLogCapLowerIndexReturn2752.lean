import SignLogCapLowerHandoff2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads (appending scanning scanPC appendPC pairPC advancePC tagPC missPC scan_call append_call)
open LogHeads.Append (parent pointer bucket Outcome)
open LogHeads.Scan (Suffix Held saved cur)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

open Signer.Scan.Attached.Route.LowerCall.Tip (matched)
open LowerFrames (seekPC addr)
open OwnerMatched.Meter (pending pending_label pending_bucket)
variable {l : Layer} {s t : MachineState} {j m : Nat} {a : Account}
    {x y : Word} {ans : BitVec 256}

open Signer.Scan.Attached.Route.LowerCall (Stop Again Transfer)
open Uniform2752.Digest (Place)
open OwnerMatched.Meter (moved)

def SaveResult (p : Place) (l : Layer) (a : Account) (j : Nat)
    (s u : MachineState) : Prop :=
  (Transfer s u ∧ u.getMem 0x18f8 = s.getMem 0x18f8 ∧ Stop p l u ∧ ∀ h v, ¬Again h l u v) ∨
  (Returned l s u ∧ Arena l (a.bump j) u ∧
    (j = 2 ∨ j = 3 → ∃ i : Fin 128, pointer u (record l j (a.len j)+24) = BitVec.ofNat 64 i.val))

theorem Arena.index_return (p : Place) (base : Arena l a s) (data : TopHash.Parsed s t ans x y)
    (row : j = 2 ∨ j = 3) (free : a.len j < capacity l j)
    (tab : HT3.Matched.Table s (a.len j) m) (small : m ≤ 128)
    (slot : TopHash.slot s = record l j (a.len j)) (pair : Both l a j (x,y))
    (ptr : s.getReg .x4 = addr j) (mode : s.getReg .x7 = 0)
    (ctrl : s.getReg .x3 = 0xb2000) (parentEq : TopHash.parent s = s.getReg .x6)
    (limit : pointer s (s.getReg .x4 + 8) = heads l j) :
    ∃ u cost, Steps SignerLog.image (pending l t) cost cost u ∧ cost ≤ 2571 ∧
      SaveResult p l a j s u := by
  have hi := (wide l row).1
  have reg := data.regs .x4 (by decide)
  have par : TopHash.parent t = t.getReg .x6 := by
    rw [data.regs .x6 (by decide),← parentEq,TopHash.parent,TopHash.parent,reg,
      data.mem _ (.inr (by rw [ptr]; rcases row with rfl|rfl <;> decide))]
  have endAt : pointer t (t.getReg .x4 + 8) = heads l j := by
    rw [← limit,reg,pointer,pointer,WordMem.getWord32_eq,WordMem.getWord32_eq,
      data.mem _ (.inr (by rw [ptr]; rcases row with rfl|rfl <;> decide))]
  have pos := (tab.space.move data.toFrame).2.1.trans slot
  obtain ⟨u,c,run,bound,v,d,xs,out,miss|saved⟩ := base.indexed_save data row free
    (moved tab data.toFrame) small pos pair (reg.trans ptr)
    ((data.regs .x7 (by decide)).trans mode) par endAt
  · obtain ⟨rfl,pc,mem⟩ := miss
    exact ⟨_,_,run,bound,.inl (miss_index p ctrl ptr hi tab.space slot free data.toFrame out pc mem)⟩
  obtain ⟨pc,write,done,inside,tag,arena⟩ := saved
  have low : ((pending l t).getReg .x4).toNat < 0xc0000 := by
    change (t.getReg .x4).toNat < _
    rw [reg,ptr]; rcases row with rfl|rfl <;> decide
  have smallSlot : ((pending l t).getReg .x8).toNat + 32 ≤ 0xfcf000 := by
    change (TopHash.slot t).toNat + 32 ≤ _
    rw [pos]; exact ((room_live hi free (latest l j _)).bounds hi).2
  have post := posted out hi inside write done low smallSlot
  exact ⟨_,_,run,bound,.inr ⟨returned_index tab.space hi slot free data.toFrame post pc,
    arena,fun _ => tag⟩⟩

#print axioms Arena.index_return
end Alias29.U2752.LogHeap.Meter
