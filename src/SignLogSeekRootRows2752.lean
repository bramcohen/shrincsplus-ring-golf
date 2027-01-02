import SignLogSeekRowRun2752

/-!
The two seek-window words the root row returns to from the indexed scan helper, on the log image
(G-pair44, G-adv51).

* `scanPC_eq`, `pairPC_eq`, `advancePC_eq`: the helper's call site and its two return points are
  seek words 38, 44 and 51.
* `pair44`: from word 44 (the side-bit branch after the cursor store), four steps order the drawn
  record `x20` and the partner `x16 − 32` by the side bit into x17/x18 and jump to the matched word.
  Words 44 to 46 and 48 to 49 are the shared `TopSeek.code`; the jumps at 47 and 50 are the layer's
  own (to word 115 on ht2/ht1, 99 on ht0).
* `adv51`: from word 51, `Window.advance` (STEP + 1, CUR 0, back to the seek word) in four steps.

No hypotheses beyond each lemma's own.
-/

namespace Alias29.U2752.LogHeap.Seek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose seekPC)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

open TopSeek
variable {l : Layer} {s : MachineState}

abbrev sideTest.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ne (.reg .x14) (.c 0#64) (.c 0x1010#64) (.c 0x1004#64)), .branch, 1, 1⟩
theorem sideTest : (symRun {} (TopSeek.part 44 1) 0x1000 1) = some sideTest.res := by rfl
abbrev leftPair.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r17 := (.reg .x20), r18 := (.bin .add (.reg .x16) (.c 0xffffffffffffffe0#64)) }, [], []⟩, (.c 0x1008#64), .fuel, 2, 2⟩
theorem leftPair : (symRun {} (TopSeek.part 45 2) 0x1000 2) = some leftPair.res := by rfl
abbrev rightPair.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r17 := (.bin .add (.reg .x16) (.c 0xffffffffffffffe0#64)), r18 := (.reg .x20) }, [], []⟩, (.c 0x1008#64), .fuel, 2, 2⟩
theorem rightPair : (symRun {} (TopSeek.part 48 2) 0x1000 2) = some rightPair.res := by rfl

theorem scanPC_eq (l : Layer) : LogHeads.scanPC l = loc (seekPC l) 38 := by cases l <;> decide
theorem pairPC_eq (l : Layer) : LogHeads.pairPC l = loc (seekPC l) 44 := by cases l <;> decide
theorem advancePC_eq (l : Layer) : LogHeads.advancePC l = loc (seekPC l) 51 := by cases l <;> decide

/-- The closing jump of a pair branch: word `i` of the layer jumps to the matched word. -/
private theorem pair_jump {i : ℕ} (hi : i = 47 ∨ i = 50) (pc : s.pc = loc (seekPC l) i) :
    Steps (block l) s 1 1 (s.setPC (loc (seekPC l) (LowerSeek.matchedIndex (seekPC l)))) := by
  have site := CodeAt.sub (placed l) i 1 (by rcases hi with rfl|rfl <;> cases l <;> decide)
  have at0 : s.pc = seekPC l + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (4 * 0) := by
    rw [pc]; exact (BitVec.add_zero _).symm
  rcases hi with rfl|rfl <;> cases l
  · refine LogHeads.Append.one (m := .jal .x0 0x110) (CodeAt.fetch_at site 0 _ rfl s at0) rfl rfl ?_
    rw [Micro.exec,pc]; rfl
  · refine LogHeads.Append.one (m := .jal .x0 0x110) (CodeAt.fetch_at site 0 _ rfl s at0) rfl rfl ?_
    rw [Micro.exec,pc]; rfl
  · refine LogHeads.Append.one (m := .jal .x0 0xd0) (CodeAt.fetch_at site 0 _ rfl s at0) rfl rfl ?_
    rw [Micro.exec,pc]; rfl
  · refine LogHeads.Append.one (m := .jal .x0 0x104) (CodeAt.fetch_at site 0 _ rfl s at0) rfl rfl ?_
    rw [Micro.exec,pc]; rfl
  · refine LogHeads.Append.one (m := .jal .x0 0x104) (CodeAt.fetch_at site 0 _ rfl s at0) rfl rfl ?_
    rw [Micro.exec,pc]; rfl
  · refine LogHeads.Append.one (m := .jal .x0 0xc4) (CodeAt.fetch_at site 0 _ rfl s at0) rfl rfl ?_
    rw [Micro.exec,pc]; rfl

/-- G-pair44: the pair the root helper found, ordered by the side bit, at the matched word. -/
theorem pair44 (pc : s.pc = loc (seekPC l) 44) :
    ∃ t, Steps (block l) s 4 4 t ∧ t.pc = loc (seekPC l) (LowerSeek.matchedIndex (seekPC l)) ∧
      Kept s t ∧ t.getReg .x4 = s.getReg .x4 ∧
      t.getReg .x17 = (if s.getReg .x14 != 0 then s.getReg .x16 - 32 else s.getReg .x20) ∧
      t.getReg .x18 = (if s.getReg .x14 != 0 then s.getReg .x20 else s.getReg .x16 - 32) := by
  have c := shared l
  let a := out (seekPC l) 44 sideTest.res s
  have test : Steps (block l) s 1 1 a :=
    c.segment sideTest rfl (by decide) (by intro l; cases l <;> rfl) pc trivial
  have ap : a.pc = loc (seekPC l) (if s.getReg .x14 != 0 then 48 else 45) :=
    branch 0x1010 0x1004 rfl (by decide) (by decide)
  have ka : Kept s a := kept rfl rfl
  have minus : s.getReg .x16 + 18446744073709551584#64 = s.getReg .x16 - 32 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  by_cases side : (s.getReg .x14 != 0) = true
  · rw [if_pos side] at ap
    rw [if_pos side,if_pos side]
    let b := out (seekPC l) 48 rightPair.res a
    have two : Steps (block l) a 2 2 b :=
      c.segment rightPair rfl (by decide) (by intro l; cases l <;> rfl) ap trivial
    have bp : b.pc = loc (seekPC l) 50 := dest (x := 0x1008) rfl (by decide)
    have kb : Kept a b := kept rfl rfl
    have j := pair_jump (l := l) (.inr rfl) bp
    exact ⟨_,(test.trans two).trans j,rfl,ka.trans (kb.trans ⟨fun _ _ => rfl,rfl⟩),rfl,minus,rfl⟩
  · rw [if_neg side] at ap
    rw [if_neg side,if_neg side]
    let b := out (seekPC l) 45 leftPair.res a
    have two : Steps (block l) a 2 2 b :=
      c.segment leftPair rfl (by decide) (by intro l; cases l <;> rfl) ap trivial
    have bp : b.pc = loc (seekPC l) 47 := dest (x := 0x1008) rfl (by decide)
    have kb : Kept a b := kept rfl rfl
    have j := pair_jump (l := l) (.inl rfl) bp
    exact ⟨_,(test.trans two).trans j,rfl,ka.trans (kb.trans ⟨fun _ _ => rfl,rfl⟩),rfl,rfl,minus⟩

/-- G-adv51: the advance the root helper returns to when no partner has the drawn label. -/
theorem adv51 (pc : s.pc = LogHeads.advancePC l) (valid : Span (s.getReg .x4) 64) :
    ∃ t, Steps (block l) s 4 4 t ∧ t.pc = seekPC l ∧ Write s t (incWord s) ∧
      t.getReg .x13 = s.getReg .x13 + 1 :=
  (shared l).advance (by rw [pc,advancePC_eq]) valid

end Alias29.U2752.LogHeap.Seek
