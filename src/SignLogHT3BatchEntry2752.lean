import SignLogHT3WalkRunCont2752
import SignLogHT3WalkRootExit2752
import TopBatchDispatch2752

/-!
Entry into the second pass (docs/reduction/SignLogHT3WalkReturnPlan2752.md, "Descent design").
Both first-pass exits that do not return reach the seek in mode one with `x4 = x28 = frame 823`:
a full seek through `TopBatch.full` (4 steps), a twinned root match through the root offer
and `TopBatch.restart` (6 + 2 + 3 steps). Memory is unchanged by the transfer, so the
first-pass heap and records carry over with the exit's counts.

* `Start b r M c st cur v` : the state at the first batch seek; its cursors agree with `cur` below the root.
* `start_of_full` / `start_of_restart` : the two transfers.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc Kept)

variable {im : Image} {b rb ra : Word} {r s t v : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

/-- The state at the first seek of the second pass. -/
structure Start (b : Word) (r : MachineState) (M : Nat → Nat) (c st : Nat → Nat)
    (cur : Nat → Word) (v : MachineState) : Prop where
  pc : v.pc = b
  mode : v.getReg .x7 = 1
  ptr : v.getReg .x4 = frame 823
  shape : Shape r M
  heap : ∃ cur', Heap r v c st cur' ∧ JoinsOk r c st cur' ∧ ∀ j, 2 ≤ j → cur' j = cur j
  records : Records v
  regs : ∀ i ∈ kept, v.getReg i = r.getReg i

theorem seek_loc (b : Word) : TopBatch.seek (loc b 159) = b := by
  simp only [TopBatch.seek, loc]; bv_omega

theorem x4_not_kept : Reg.x4 ∉ kept := by decide
theorem x7_not_kept : Reg.x7 ∉ kept := by decide

theorem start_of_transfer {u : MachineState} {cur₀ : Nat → Word} (x28 : r.getReg .x28 = frame 823)
    (shape : Shape r M) (heap : Heap r u c st cur) (jo : JoinsOk r c st cur)
    (ag : ∀ j, 2 ≤ j → cur j = cur₀ j) (rec : Records u)
    (regs : ∀ i ∈ kept, u.getReg i = r.getReg i)
    (pc : v.pc = b) (x4 : v.getReg .x4 = u.getReg .x28) (x7 : v.getReg .x7 = 1)
    (keep : RegsPreserved [.x4,.x7] u v) (mem : v.mem = u.mem) :
    Start b r M c st cur₀ v := by
  have kept_ne {i : Reg} (h : i ∈ kept) : i ∉ [Reg.x4, Reg.x7] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl)
    · exact x4_not_kept h
    · exact x7_not_kept h
  refine ⟨pc, x7, ?_, shape, ⟨cur, heap.congr mem, jo, ag⟩, rec.congr mem, ?_⟩
  · rw [x4, regs .x28 (by decide), x28]
  · intro i hi; rw [keep i (kept_ne hi)]; exact regs i hi

/-- A full seek exit enters the second pass. -/
theorem start_of_full (batch : CodeAt im (loc b 159) TopBatch.code)
    (x28 : r.getReg .x28 = frame 823) {k : Nat}
    (inv : Inv b r M (.seek k) s c st cur) (keep : Kept s t) (pc : t.pc = loc b 159) :
    ∃ v, Steps im t 4 4 v ∧ Start b r M c st cur v := by
  have m7 : t.getReg .x7 = 0 := by rw [keep.regs .x7 (by decide)]; exact inv.mode
  obtain ⟨v, run, vpc, x4, x7, kp, mem⟩ := TopBatch.full batch pc m7
  refine ⟨v, run, start_of_transfer x28 inv.shape (inv.heap.congr keep.mem)
    (inv.joinsOk (fun _ e => by cases e)) (fun _ _ => rfl)
    (inv.records.congr keep.mem) ?_ (by rw [vpc, seek_loc]) x4 x7 kp mem⟩
  intro i hi; rw [keep.regs i (kept_safe hi)]; exact inv.regs i hi

/-- A twinned root match enters the second pass. -/
theorem start_of_restart (batch : CodeAt im (loc b 159) TopBatch.code)
    (ret : TopCall.Code im rb) (hb : rb + 0x4b4 = loc b 159 + 4)
    (x28 : r.getReg .x28 = frame 823) (shape : Shape r M) {u : MachineState}
    (h : RootOffer b rb ra r M c st cur u t) (flag : u.getReg .x26 ≠ 0) :
    ∃ v, Steps im t 5 5 v ∧ Start b r M c st cur v := by
  have run := h.restart ret flag
  obtain ⟨cur', heap, jo, ag⟩ := h.heap
  let t' := t.setPC (rb + 0x4b4)
  have pc' : t'.pc = TopBatch.atPC (loc b 159) 1 := by
    show rb + 0x4b4 = _; rw [hb]; rfl
  obtain ⟨v, run2, vpc, x4, x7, kp, mem⟩ := TopBatch.restart batch pc'
  have g (q : Reg) : t'.getReg q = t.getReg q := MachineState.getReg_setPC
  have tm : t'.mem = t.mem := by show (t.setPC (rb + 0x4b4)).mem = t.mem; simp only [MachineState.setPC]
  refine ⟨v, run.trans run2, start_of_transfer x28 shape (heap.congr tm) jo ag (h.records.congr tm) ?_
    (by rw [vpc, seek_loc]) x4 x7 kp mem⟩
  intro i hi; rw [g]; exact h.regs i hi

#print axioms start_of_full
#print axioms start_of_restart

end Alias29.U2752.SignerLog.HT3Walk
