import Top2752ScanUseStep

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
open Alias29.U2752.TopBatch.Next (clob)
set_option autoImplicit false

variable {im : Image} {b : Word}

theorem put_congr {s u : MachineState} (h : u.mem = s.mem) (n v : Nat) :
    (TopBatch.put u n v).mem = (TopBatch.put s n v).mem := by
  simp only [TopBatch.put, WordMem.setWord32_eq, MachineState.setMem, MachineState.getMem, h]

private theorem trunc (x : Nat) : (TopBatch.w x).truncate 32 = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp [TopBatch.w]

theorem saved_put {g : TopBatch.Next.Layout} {u t : MachineState} {xs : TopBatch.Items}
    (ready : TopBatch.Next.Ready g u xs)
    {x : Nat} (saved : TopCombine.Saved u t (TopBatch.w x)) :
    t.mem = (TopBatch.put (TopBatch.put u (g.pos xs) x) (g.f + 52) (g.pos xs + 4)).mem := by
  rw [saved.mem, TopCombine.inserted, ready.ctl.frame, ready.position,
    show TopBatch.w g.f + 52 = TopBatch.w (g.f + 52) from bv_ofNat_add _ _,
    show TopBatch.w (g.pos xs) + 4 = TopBatch.w (g.pos xs + 4) from bv_ofNat_add _ _,
    trunc, trunc]
  rfl

theorem dest2 (b : Word) : HT3.Matched.destination b 2 = TopCombine.loc b 342 := by
  unfold HT3.Matched.destination; simp

theorem hit_step (c : TopBatch.BatchImage im b) {g : TopBatch.Next.Layout} {s : MachineState}
    {xs : TopBatch.Items} {i j : Nat} (pc : s.pc = TopCombine.loc b 324)
    (h : TopBatch.Next.Cursor g s xs i j)
    (live : j < g.n) (hit : TopCombine.label s .x29 = TopCombine.label s .x31) :
    ∃ u, TopBatch.Next.Query g s u i j ∧
      ((∃ t k, Steps im s k k t ∧ k ≤ 7 * g.r + 16 ∧ TopCombine.Skipped u g.r ∧
          t.pc = TopCombine.loc b 240 ∧ TopBatch.Next.Cursor g t xs i (j + 1) ∧ t.mem = s.mem ∧
          RegsPreserved clob s t ∧ t.getReg .x17 = TopBatch.w (TopBatch.read s (g.row i)) ∧
          t.getReg .x18 = TopBatch.w (TopBatch.read s (g.col j))) ∨
       (∃ t k l, Steps im s k k t ∧ k ≤ 7 * g.r + 16 ∧ l < g.r ∧ TopCombine.Skipped u l ∧
          TopCombine.agrees u (TopCombine.slot u l) ∧ RegsPreserved clob s t ∧
          t.mem = (TopBatch.put (TopBatch.put s (g.pos xs) (g.a + 32 * l)) (g.f + 52)
            (g.pos xs + 4)).mem ∧
          ((t.pc = TopCombine.loc b 324 ∧ xs.length + 1 < g.cap ∧
              t.getReg .x29 = TopBatch.w (g.row i) ∧ t.getReg .x31 = TopBatch.w (g.col (j + 1))) ∨
            (t.pc = TopCombine.loc b 351 ∧ xs.length + 1 = g.cap)))) := by
  obtain ⟨v, cmp, atNext, regs, mem, left, right, here⟩ :=
    TopBatch.Next.compare_one c pc h live
  rw [if_neg (by rw [hit]; simp)] at here
  obtain ⟨u, openOld, lookup, st, start, last⟩ := TopCombine.old_start c.combine here
    atNext.ready.ctl.ne atNext.ready.ctl.frameSpan
  rw [atNext.ready.ctl.frame, show TopBatch.w g.f + 0 = TopBatch.w g.f from BitVec.add_zero _,
    TopBatch.word_read, atNext.ready.data.start] at start
  rw [atNext.ready.ctl.frame,
    show TopBatch.w g.f + 44 = TopBatch.w (g.f + 44) from bv_ofNat_add _ _,
    TopBatch.word_read, atNext.ready.data.complete] at last
  have query : TopBatch.Next.Query g s u i j :=
    ⟨st.mem.trans mem, hit, st.ptrL.trans left, st.ptrR.trans right, start, last⟩
  have cur := atNext.advance st.kept st.mem
  have slots := g.slots.2
  have bound := g.array.2
  have valid : TopCombine.span (u.getReg .x8) (32 * g.r) := by
    rw [start, TopCombine.span, TopBatch.small (by omega), MEMORY_BYTES]
    exact ⟨g.slots.1, by omega⟩
  have lim : (u.getReg .x9).toNat = (u.getReg .x8).toNat + 32 * g.r := by
    rw [last, start, TopBatch.small (by omega), TopBatch.small (by omega)]
  obtain ⟨t, k, run, upper, fixed, result⟩ :=
    TopCombine.oldPairs c.combine lookup g.r valid lim cur.writable
  have all := (cmp.trans openOld).trans run
  have kept : RegsPreserved clob s t :=
    (regs.trans st.kept (c := clob) (fun _ e => e) (by decide)).trans fixed
      (fun _ e => e) (by decide)
  refine ⟨u, query, ?_⟩
  rcases result with ⟨none, count, exit, same⟩ | ⟨l, lt, prev, ok, count, exit, save, _, _⟩
  · exact .inl ⟨t, _, all, by omega, none, exit, cur.advance fixed same,
      same.trans query.mem, kept, (fixed _ (by decide)).trans query.left,
      (fixed _ (by decide)).trans query.right⟩
  · have slotE : TopCombine.slot u l = TopBatch.w (g.a + 32 * l) := by
      rw [TopCombine.slot, start]; exact bv_ofNat_add _ _
    rw [slotE] at save
    have memE := saved_put cur.ready save
    have rest : t.mem = (TopBatch.put (TopBatch.put s (g.pos xs) (g.a + 32 * l)) (g.f + 52)
        (g.pos xs + 4)).mem := by
      rw [memE, put_congr (put_congr query.mem _ _) _ _]
    refine .inr ⟨t, _, l, all, by omega, lt, prev, ok, kept, rest, ?_⟩
    split at exit
    · rename_i openSlot
      refine .inl ⟨exit, cur.remaining.mp openSlot, (fixed _ (by decide)).trans cur.left, ?_⟩
      rw [fixed _ (by decide), cur.right]
    · rename_i full
      have room := cur.room
      have e2 : ¬ (xs.length + 1 < g.cap) := fun h => full (cur.remaining.mpr h)
      exact .inr ⟨exit, by omega⟩

#print axioms hit_step

/-- Words outside the combine's writes: the list area of frame `P`, its USED word, and its
output. -/
def Away (P : Nat) (p : Word) : Prop :=
  ¬ Writes P (2 * HT3.Frames.capacity P) p ∧
  (p.toNat + 8 ≤ 0x92000 + 64 * P + 40 ∨ 0x92000 + 64 * P + 56 ≤ p.toNat) ∧
  (p.toNat + 8 ≤ outAt P ∨ outAt P + 4 * HT3.Frames.capacity P ≤ p.toNat)

end Alias29.U2752.Top.Mem
