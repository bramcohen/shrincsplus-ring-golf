import Top2752ScanJoinOne
import Top2752ScanLoopEntry
import Top2752ScanMoreIndices
import Top2752ScanFinished
import Top2752ScanDescend

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

variable {im : Image} {b : Word}

/-- The slot labels of a finished frame. -/
def lrOf (i : Nat) : Nat → Ent → Nat × Nat := if 412 ≤ i then tipLR else joinLR i

/-- The slot capacity of a finished frame. -/
def cOf (i : Nat) : Nat := if 412 ≤ i then 5 else 2 * HT3.Frames.capacity i

/-- The children's data of join `P` in the heap `H`. -/
def chOf (H : Heap) (P : Nat) : Ch :=
  ⟨(H (2 * P)).es.take (H (2 * P)).done, (H (2 * P + 1)).es.take (H (2 * P + 1)).done,
    (H (2 * P)).es.drop (H (2 * P)).done, (H (2 * P + 1)).es.drop (H (2 * P + 1)).done,
    lrOf (2 * P), lrOf (2 * P + 1), cOf (2 * P), cOf (2 * P + 1)⟩

structure JoinPre (b : Word) (T : Leaves) (P : Nat) (H : Heap) (s : MachineState) : Prop where
  pc : s.pc = TopCombine.loc b 141
  frame : s.getReg .x4 = addr P
  mode : s.getReg .x7 = 1
  held : HeldW T P (chOf H P) s (H P).es
  cursor : CursorB s P (chOf H P).X (chOf H P).Y (H P).s (H P).q
  draws : (H P).s ≤ (chOf H P).X.length + (chOf H P).Y.length
  left : FinishedFrame s (2 * P) (H (2 * P))
  right : FinishedFrame s (2 * P + 1) (H (2 * P + 1))
  /-- Taken as given: OUT. -/
  out : TopBatch.read s (0x92000 + 64 * P + 48) = outAt P
  /-- Taken as given: STOP = OUT + 4 cap. -/
  stop : TopBatch.read s (0x92000 + 64 * P + 56) = outAt P + 4 * HT3.Frames.capacity P
  /-- Taken as given: USED = OUT. -/
  used : TopBatch.read s (0x92000 + 64 * P + 52) = outAt P
  /-- Taken as given. -/
  small : SmallLR (H P).es

/-- The memory a join keeps: outside its writes, its words 24 and 40 to 55, and its output. -/
def JoinKept (P : Nat) (p : Word) : Prop := Away P p ∧ p ≠ frameAt P 24

structure JoinBatchOut (b : Word) (T : Leaves) (P : Nat) (s u : MachineState) (H' : Heap)
    (cost : ExecCost) : Prop where
  pc : u.pc = if P = 2 then TopBatch.combine (TopCombine.loc b 300)
    else TopBatch.seek (TopCombine.loc b 300)
  frame : u.getReg .x4 = addr (P - 1)
  mode : u.getReg .x7 = if P = 2 then 2 else 1
  env : Env u T (P - 1)
  fin : FinishedFrame u P (H' P)
  regs : RegsPreserved (visitRegs ++ entryRegs) s u
  mem : ∀ p, JoinKept P p → u.getMem p = s.getMem p
  fair : Fair cost

/-- The step allowance of a join. -/
def joinSteps (P : Nat) : Nat :=
  completeSteps P + (11 + HT3.Frames.capacity (2 * P) * (HT3.Frames.capacity (2 * P + 1) + 1) *
    turnB P + (8 * HT3.Frames.capacity P + 10))

variable {T : Leaves} {P : Nat} {H : Heap}

private theorem wideF : ∀ i, i < 824 → 0xc0000 ≤ (lists i).toNat ∧
    (lists i).toNat + 64 * HT3.Frames.capacity i ≤ 2^24 := by
  decide +kernel

theorem FinishedFrame.done_le {s : MachineState} {i : Nat} {v : NodeB}
    (f : FinishedFrame s i v) : v.done ≤ v.es.length :=
  f.bound.trans (Nat.min_le_right _ _)

theorem chOf_X (H : Heap) (P : Nat) (h : (H (2 * P)).done ≤ (H (2 * P)).es.length) :
    (chOf H P).X.length = (H (2 * P)).done := by
  simp only [chOf, List.length_take]; omega

theorem chOf_Y (H : Heap) (P : Nat) (h : (H (2 * P + 1)).done ≤ (H (2 * P + 1)).es.length) :
    (chOf H P).Y.length = (H (2 * P + 1)).done := by
  simp only [chOf, List.length_take]; omega

/-- The node of `batchNode` at a join, with the completion as `runB`. -/
theorem batchNode_join (hP : P < 412) (fuel : (chOf H P).X.length + (chOf H P).Y.length =
      (H (2 * P)).done + (H (2 * P + 1)).done) :
    batchNode T P H =
      runB P (chOf H P) (capAt P + (chOf H P).X.length + (chOf H P).Y.length) (H P).es (H P).s
        (H P).q >>= fun F =>
      useB P (H (2 * P)).es (H (2 * P + 1)).es F
          ((pairsB P (H (2 * P)).es (H (2 * P + 1)).es (H (2 * P)).use (H (2 * P + 1)).use).take
            (capAt P)) F [] >>= fun r =>
        pure (setH H P ⟨r.1, (H P).s, (H P).q, F.length, loneB r.1 r.2⟩) := by
  rw [batchNode, if_neg (by omega)]
  simp only [runB, chOf, List.take_append_drop]
  rw [show capAt P + (H (2 * P)).done + (H (2 * P + 1)).done =
    capAt P + ((H (2 * P)).es.take (H (2 * P)).done).length +
      ((H (2 * P + 1)).es.take (H (2 * P + 1)).done).length by
    simp only [chOf] at fuel; omega]

/-- The children of `JoinPre` as `Kid`s at a later state that kept their memory. -/
theorem JoinPre.kids (hP : 2 ≤ P) (hP2 : P < 412) {s u : MachineState}
    (h : JoinPre b T P H s)
    (same : ∀ p, ¬ Writes P (capAt P) p → p ≠ frameAt P 24 → u.getMem p = s.getMem p) :
    Kid u (2 * P) (H (2 * P)).es (lrOf (2 * P)) (cOf (2 * P)) (H (2 * P)).use ∧
      Kid u (2 * P + 1) (H (2 * P + 1)).es (lrOf (2 * P + 1)) (cOf (2 * P + 1))
        (H (2 * P + 1)).use := by
  have P8 : P < 824 := by omega
  have keep (i : Nat) (hi : i = 2 * P ∨ i = 2 * P + 1) (v : NodeB) (f : FinishedFrame s i v) :
      FinishedFrame u i v := by
    have i8 : i < 824 := by omega
    have ne : i ≠ P := by omega
    refine f.keep i8 (fun off ho => same _ ?_ ?_) (fun p hp => same p ?_ ?_)
    · rintro (⟨a1, a2⟩ | e | ⟨a1, a2⟩)
      · rw [frame_nat i8 (by omega)] at a2; omega
      · have := congrArg BitVec.toNat e
        rw [frame_nat i8 (by omega), addr_nat' P8] at this; omega
      · rw [frame_nat i8 (by omega)] at a1 a2
        have := (wideF P P8).1
        omega
    · exact frame_ne i8 P8 (by omega) (by decide) (Or.inl ne)
    · rintro (⟨a1, a2⟩ | e | ⟨a1, a2⟩)
      · have := (wideF i i8).1; omega
      · have := congrArg BitVec.toNat e
        rw [addr_nat' P8] at this
        have := (wideF i i8).1
        omega
      · have := wide_mono (show P < i by omega) i8
        have := capAt_le hP
        omega
    · intro e
      have := congrArg BitVec.toNat e
      rw [frame_nat P8 (by decide)] at this
      have := (wideF i i8).1
      omega
  exact ⟨(keep _ (.inl rfl) _ h.left).kid, (keep _ (.inr rfl) _ h.right).kid⟩

#print axioms batchNode_join
#print axioms JoinPre.kids

end Alias29.U2752.Top.Mem
