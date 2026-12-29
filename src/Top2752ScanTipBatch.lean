import Top2752ScanTipEnd

/-!
# Recovery at a tip: one batch step

Status: proves `batchNode` at a tip in recovery mode (x7 = 1), from seek at frame `j` to seek at
frame `j - 1`; not shown: the joins, and the loop over the frames.

Definitions. `TipDone s T j H t H'`: the end of the step: `H'` is `setH H j` of the five entries,
with `done = 5` and `use = loneB es (range 5)`; t is at seek with x4 = frame `j - 1`, x7 = 1,
`Env t T (j - 1)`, the five entries in `Node t j`, USED and the pointer list of frame `j` hold the
lone slots, the registers outside `visitRegs ++ [x7]` are kept and every word outside the frame's
writes is kept.

Statement (`tip_batch`). At tip `j` (`412 ≤ j < 824`), from seek with x4 = frame `j`, x7 = 1,
`Env s T j` and `Node s j (H j).es tipLR 5`, the machine simulates `batchNode T j H` within
`111·5 + 4 + 86` steps, ending in `TipDone` with a `Fair` cost. `tip_batch_counted` additionally gives
exactly `5 - (H j).es.length` compression blocks and retains COMPLETE and OUT of this frame.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

variable {im : Image} {b : Word}

theorem own_bounds {j : Nat} (hj : 412 ≤ j) (hj' : j < 824) {p : Word} (h : Own j 5 p) :
    p.toNat + 8 ≤ 0x92000 + 64 * j + 32 ∨
      ((lists j).toNat ≤ p.toNat ∧ p.toNat + 8 ≤ (lists j).toNat + 32 * 5) := by
  obtain ⟨-, -, AD, DL, -⟩ := out_facts j hj'
  rw [cap_tip hj] at AD DL
  rcases h with rfl | rfl | ⟨i, hi, k, hk, rfl⟩
  · left; rw [frame_nat hj' (by decide)]; omega
  · left; rw [frame_nat hj' (by decide)]
  · right
    have e : (slotAt j i + BitVec.ofNat 64 (8 * k)).toNat = (lists j).toNat + 32 * i + 8 * k := by
      simp only [slotAt, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [e]; omega

def TipDone (s : MachineState) (T : Leaves) (b : Word) (j : Nat) (H : Heap) (t : MachineState)
    (H' : Heap) : Prop :=
  ∃ es : List Ent,
    H' = setH H j ⟨es, (H j).s, (H j).q, 5, loneB es (List.range 5)⟩ ∧ es.length = 5 ∧
    t.pc = TopCombine.loc b 141 ∧ t.getReg .x4 = addr (j - 1) ∧ t.getReg .x7 = 1 ∧
    Env t T (j - 1) ∧ Node t j es tipLR 5 ∧
    TopBatch.read t (0x92000 + 64 * j + 52) = outAt j + 4 * (loneB es (List.range 5)).length ∧
    TopBatch.Output t (outAt j) ((loneB es (List.range 5)).map fun i => (lists j).toNat + 32 * i) ∧
    RegsPreserved (visitRegs ++ [.x7]) s t ∧
    (∀ p : Word, ¬ Writes j 5 p →
      (p.toNat + 8 ≤ 0x92000 + 64 * j + 44 ∨ 0x92000 + 64 * j + 56 ≤ p.toNat) →
      (p.toNat + 8 ≤ outAt j ∨ outAt j + 20 ≤ p.toNat) → t.getMem p = s.getMem p)

private theorem end_regs : ∀ r ∈ ([.x4, .x7, .x8, .x9, .x13, .x14, .x15] : List Reg),
    r ∈ visitRegs ++ [.x7] := by decide

theorem tip_batch_counted (c : HT3.Matched.Blocks im b) (T : Leaves) {j : Nat} (hj : 412 ≤ j)
    (hj' : j < 824) (H : Heap) {s : MachineState} (pc : s.pc = TopCombine.loc b 141)
    (p4 : s.getReg .x4 = addr j) (p7 : s.getReg .x7 = 1) (env : Env s T j)
    (node : Node s j (H j).es tipLR 5) :
    SimRun im s (batchNode T j H) (111 * 5 + 4 + 86)
      (fun t H' c => TipDone s T b j H t H' ∧ Fair c ∧
        c.blocks = 5 - (H j).es.length ∧
        TopBatch.read t (0x92000 + 64 * j + 44) = (lists j).toNat + 32 * 5 ∧
        half t (frameAt j 48) 0 = outAt j) := by
  have len0 := node.bound
  obtain ⟨-, -, AD, -, AL⟩ := out_facts j hj'
  rw [cap_tip hj] at AD
  unfold batchNode; rw [if_pos hj]
  have run := tips_loop_counted c T hj hj' (5 - (H j).es.length) s (H j).es (by omega) pc p4 p7 env node
  refine (SimRun.bind run (m₂ := 86)
    (P₂ := fun _ _ _ v H' c => TipDone s T b j H v H' ∧ Fair c ∧ c.blocks = 0 ∧
      TopBatch.read v (0x92000 + 64 * j + 44) = (lists j).toNat + 32 * 5 ∧
      half v (frameAt j 48) 0 = outAt j) ?_).conseq (by omega) ?_
  · rintro t es c₁ ⟨⟨tpc, t4, t7, envT, nodeT, lenT, regsT, memT, -⟩, -⟩ -
    obtain ⟨u, n, run2, hn, upc, u4, u7, regsU, complete, kept, usedU, outU, memU⟩ :=
      tip_end_layout c hj hj' tpc t4 envT.root t7 (envT.statics j (by omega) le_rfl hj')
        (envT.outs j (by omega) le_rfl hj') nodeT lenT
    refine (SimRun.of_steps_val _ run2).conseq hn ?_
    rintro v H' cost ⟨rfl, rfl, rfl⟩ -
    refine ⟨⟨es, by rw [lenT], lenT, upc, u4, u7, ?_, ?_, usedU, outU, ?_, ?_⟩,
      fair_steps run2, rfl, complete, kept⟩
    · refine envT.keep (by omega) (RegsPreserved.ports regsU (by decide)) ?_ ?_ ?_
      · intro p lo hi
        exact memU p (.inl (by omega)) (.inl (by omega))
      · intro i h1 h2 h3 off ho
        have o : off ≤ 48 := by simp at ho; omega
        have fn := frame_nat h3 (show off < 64 by omega)
        exact memU _ (.inl (by rw [fn]; omega)) (.inl (by rw [fn]; omega))
      · rw [memU 0x2008 (.inl (by show 0x2008 + 8 ≤ _; omega))
        (.inl (by show 0x2008 + 8 ≤ outAt j; omega))]
        exact envT.tree
    · refine node_congr (fun p hp => ?_) nodeT
      rcases own_bounds hj hj' hp with h | ⟨h1, h2⟩
      · exact memU p (.inl (by omega)) (.inl (by omega))
      · exact memU p (.inr (by omega)) (.inl (by omega))
    · intro r hr
      exact (regsU r (fun h => hr (end_regs r h))).trans (regsT r (fun h => hr (List.mem_append_left _ h)))
    · intro p hw h1 h2
      exact (memU p h1 h2).trans (memT p hw)
  · rintro v H' cost ⟨t, es, c₁, c₂, ⟨⟨-, -, -, -, -, -, -, -, f1⟩, b1⟩, -,
      ⟨done, f2, b2, complete, kept⟩, -, rfl⟩ -
    exact ⟨done, Fair.add f1 f2, by simp only [ExecCost.add, b1, b2, Nat.add_zero],
      complete, kept⟩

theorem tip_batch (c : HT3.Matched.Blocks im b) (T : Leaves) {j : Nat} (hj : 412 ≤ j)
    (hj' : j < 824) (H : Heap) {s : MachineState} (pc : s.pc = TopCombine.loc b 141)
    (p4 : s.getReg .x4 = addr j) (p7 : s.getReg .x7 = 1) (env : Env s T j)
    (node : Node s j (H j).es tipLR 5) :
    SimRun im s (batchNode T j H) (111 * 5 + 4 + 86)
      (fun t H' c => TipDone s T b j H t H' ∧ Fair c) := by
  exact (tip_batch_counted c T hj hj' H pc p4 p7 env node).conseq le_rfl
    fun _ _ _ h _ => ⟨h.1, h.2.1⟩

#print axioms tip_batch_counted
#print axioms tip_batch

end Alias29.U2752.Top.Mem
