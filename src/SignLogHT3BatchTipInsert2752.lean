import SignLogHT3BatchTipFinish2752

/-!
A tip insertion in the second pass (docs/reduction/SignLogHT3WalkReturnPlan2752.md,
"Descent design", step 1 at a tip). It is the first-pass tip event without the invariant
of the lazy schedule: in mode one the twin scan returns to the seek of the same frame.

* `tip_insert_one` : at the seek of a nonroot tip with room, in mode one, one HASH block and at
  most `7c + 93` cycles store the next record, keep the heap (count one higher), the records,
  the registers outside `storeScratch`, and change memory only in the frame word, the packet
  and the tip's list.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {im : Image} {b : Word} {r s : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem tip_insert_one (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (heap : Heap r s c st cur) (shape : Shape r M) (rec : Records s) (ports : TopHash.Ports s)
    {k : Nat} (pc : s.pc = b) (ptr : s.getReg .x4 = frame k) (x6 : s.getReg .x6 = frame 1)
    (x7 : s.getReg .x7 = 1) (lo : 412 ≤ k) (hk : k < 824) (room : c k < cap k) (hash : Hash) :
    ∃ v o, FixedSegment im hash (Eq v) s 1 o ∧ o ≤ 7 * c k + 93 ∧ v.pc = b ∧
      v.getReg .x4 = frame k ∧ Heap r v (Function.update c k (c k + 1)) st cur ∧ Records v ∧
      (∀ i, i ∉ storeScratch → v.getReg i = s.getReg i) ∧
      (∀ q, q ≠ frame k → ¬ portArea q → ¬ listArea r k q → v.getMem q = s.getMem q) := by
  obtain ⟨span, roomW, tipW, ready, space, fit, modEq, aligned, entries, slotRoom, fa, before⟩ :=
    heap.tip_inputs shape ports ptr lo hk room
  have nr : s.getReg .x4 ≠ s.getReg .x6 := by
    rw [ptr, x6]; intro e; have := congrArg BitVec.toNat e
    rw [frame_nat (by omega), frame_nat (by decide)] at this; omega
  obtain ⟨t, u, v, kk, run, hkk, exit, vpc, keep, x4t, _, _, saved⟩ :=
    tip_event_any seek tips twins pc nr span roomW tipW ready space fit modEq
      aligned entries slotRoom fa before hash
  have store : Store s t u v (c k) (TopSeek.loc b 65 + 308) :=
    ⟨keep.mem, x4t, ⟨_, _, _, _, saved⟩, exit⟩
  have hv := heap.after_store shape ptr (by omega) hk room store
  have memKeep := store_mem heap shape ptr (by omega) hk room store
  have regs (i : Reg) (hi : i ∉ storeScratch) : v.getReg i = s.getReg i :=
    Store.regs keep saved exit i hi
  refine ⟨v, 6 + (79 + kk), run.fixed, by omega, ?_, ?_, hv,
    Records.after_tip rec shape heap hv lo hk memKeep, regs, memKeep⟩
  · rw [vpc, x7, target_one]
  · rw [exit.regs .x4 (by decide)]
    obtain ⟨p, parsed, _, entry⟩ := saved
    rw [entry.kept .x4 (by decide), parsed.regs .x4 (by decide), x4t, ptr]

#print axioms tip_insert_one

end Alias29.U2752.SignerLog.HT3Walk
