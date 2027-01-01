import Top2752ScanFinished
import Top2752ScanUseTurn

/-!
# Recovery turns preserve the other frames, slots and outputs

A turn can change the aligned word at offset 24 during seek, in addition to
the writes allowed by `Away` during the combine.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

variable {P i : Nat} {s t u : MachineState}

/-- Words outside the writes of a recovery turn at frame `P`. -/
def TurnAway (P : Nat) (p : Word) : Prop :=
  Away P p ∧ p ≠ frameAt P 24

/-- Memory and register preservation common to all phases of one turn. -/
structure TurnKeep (P : Nat) (s t : MachineState) : Prop where
  x3 : t.getReg .x3 = s.getReg .x3
  ports : ∀ r ∈ portRegs, t.getReg r = s.getReg r
  mem : ∀ p, TurnAway P p → t.getMem p = s.getMem p

theorem TurnKeep.trans (h : TurnKeep P s t) (g : TurnKeep P t u) : TurnKeep P s u :=
  ⟨g.x3.trans h.x3, fun r hr => (g.ports r hr).trans (h.ports r hr),
    fun p hp => (g.mem p hp).trans (h.mem p hp)⟩

/-- Seek and its list insertions can change STEP/CUR but leave the output untouched. -/
theorem LoopOutW.turnKeep {b : Word} {T : Leaves} {K : Ch} {es : List Ent}
    (h : LoopOutW b T P K s t es) (hP : 2 ≤ P) : TurnKeep P s t := by
  refine ⟨h.regs .x3 (by decide), RegsPreserved.ports h.regs ports_visit, ?_⟩
  intro p hp
  apply h.mem p _ hp.2
  intro w
  apply hp.1.1
  rcases w with a | a | ⟨lo, hi⟩
  · exact .inl a
  · exact .inr (.inl a)
  · exact .inr (.inr ⟨lo, by have := capAt_le hP; omega⟩)

/-- The seek phase does not yet touch the words of OUT, USED or STOP. -/
theorem LoopOutW.output {b : Word} {T : Leaves} {K : Ch} {es : List Ent}
    (h : LoopOutW b T P K s t es) (hP : P < 824) {off : Nat} (ho : off = 48 ∨ off = 56) :
    t.getMem (frameAt P off) = s.getMem (frameAt P off) :=
  h.mem _ (frame_not_writes hP hP (by omega) (.inr (by omega)))
    (frame_ne hP hP (by omega) (by decide) (.inr (by omega)))

/-- The combine's fresh-insertion branch already gives `Away`. -/
theorem TurnKeep.of_away (regs : RegsPreserved tipRegs s t)
    (mem : ∀ p, Away P p → t.getMem p = s.getMem p) : TurnKeep P s t :=
  ⟨regs .x3 (by decide), RegsPreserved.ports regs (by decide), fun p hp => mem p hp.1⟩

/-- Across the whole grid, row transitions can also change the two child cursors. -/
theorem TurnKeep.of_grid (regs : RegsPreserved (tipRegs ++ TopBatch.Next.clob) s t)
    (mem : ∀ p, Away P p → t.getMem p = s.getMem p) : TurnKeep P s t :=
  ⟨regs .x3 (by decide), RegsPreserved.ports regs (by decide), fun p hp => mem p hp.1⟩

/-- The two stores on a hit append one output pointer and advance USED. -/
theorem TurnKeep.put2 (hP : P < 824) {n x y : Nat} (room : n < capacity P)
    (regs : RegsPreserved TopBatch.Next.clob s t)
    (mem : t.mem = (TopBatch.put (TopBatch.put s (outAt P + 4 * n) x)
      (0x92000 + 64 * P + 52) y).mem) : TurnKeep P s t := by
  obtain ⟨-, al, -, hi, -⟩ := out_facts P hP
  have pos : TopBatch.Valid (outAt P + 4 * n) := ⟨by omega, by omega⟩
  have used : TopBatch.Valid (0x92000 + 64 * P + 52) := ⟨by omega, by omega⟩
  refine ⟨regs .x3 (by decide), RegsPreserved.ports regs (by decide), ?_⟩
  rintro p ⟨⟨-, fr, arr⟩, -⟩
  rw [getMem_of_mem mem, TopBatch.mem_other _ _ used p (by omega),
    TopBatch.mem_other _ _ pos p (by omega)]

/-- `Next.load` writes END into COMPLETE and preserves the control and port registers. -/
theorem TurnKeep.load (hP : P < 824) (regs : RegsPreserved TopCombine.scratch s t)
    (mem : t.mem = (TopBatch.completed s (0x92000 + 64 * P)).mem) : TurnKeep P s t := by
  have valid : TopBatch.Valid (0x92000 + 64 * P + 44) := ⟨by omega, by omega⟩
  refine ⟨regs .x3 (by decide), RegsPreserved.ports regs (by decide), ?_⟩
  rintro p ⟨⟨-, fr, -⟩, -⟩
  rw [getMem_of_mem mem, TopBatch.completed, TopBatch.mem_other _ _ valid p (by omega)]

theorem TurnKeep.same (regs : RegsPreserved TopBatch.Next.clob s t) (mem : t.mem = s.mem) :
    TurnKeep P s t :=
  ⟨regs .x3 (by decide), RegsPreserved.ports regs (by decide), fun p _ => getMem_of_mem mem p⟩

theorem TurnKeep.filtered {b : Word} {xs : TopBatch.Items}
    (h : TopBatch.Filtered b s t (0x92000 + 64 * P) (outAt P) xs)
    (size : xs.length ≤ capacity P) : TurnKeep P s t := by
  have := TopBatch.survivors_length xs
  refine ⟨h.regs .x3 (by decide), RegsPreserved.ports h.regs (by decide), ?_⟩
  rintro p ⟨⟨-, fr, arr⟩, -⟩
  exact h.mem p (by omega) (by omega)

private theorem turn_far (hP : P < 824) {p : Word} (lo : 0x2060 ≤ p.toNat)
    (fr : p.toNat < 0x92000 + 64 * P ∨ 0x92000 + 64 * P + 64 ≤ p.toNat)
    (ls : p.toNat + 8 ≤ (lists P).toNat ∨ outAt P + 4 * capacity P ≤ p.toNat) :
    TurnAway P p := by
  have := out_eq P hP
  refine ⟨⟨not_writes_nat hP lo (by omega) (by omega), by omega, by omega⟩, ?_⟩
  intro e
  rw [e, frame_nat hP (by decide)] at fr
  omega

theorem TurnKeep.after (h : TurnKeep P s t) (hP : P < 824) {p : Word}
    (lo : outAt P + 4 * capacity P ≤ p.toNat) : t.getMem p = s.getMem p := by
  have := lists_lo' hP
  have := out_eq P hP
  exact h.mem p (turn_far hP (by omega) (by omega) (.inr lo))

theorem TurnKeep.frame (h : TurnKeep P s t) (hP : P < 824) (hi : i < 824) (ne : i ≠ P)
    {off : Nat} (ho : off + 8 ≤ 64) :
    t.getMem (frameAt i off) = s.getMem (frameAt i off) := by
  have := frame_nat (off := off) hi (by omega)
  have := lists_lo' hP
  exact h.mem _ (turn_far hP (by omega) (by omega) (by omega))

theorem TurnKeep.comp (h : TurnKeep P s t) (hP : P < 824) (hi : i < 824) (ne : i ≠ P) :
    compOf t i = compOf s i := by
  rw [compOf, compOf, half, half, h.frame hP hi ne (by decide)]

theorem TurnKeep.saved (h : TurnKeep P s t) (hP : P < 824) {ra : Word}
    (sv : TopCall.Saved s ra) : TopCall.Saved t ra := by
  have := lists_lo' hP
  have : (0xb2000 : Word).toNat = 0xb2000 := rfl
  exact ⟨h.x3.trans sv.ctrl, (h.mem _ (turn_far hP (by omega) (by omega) (by omega))).trans sv.link⟩

/-- Carry the environment below the active frame. Scratch includes the tree word,
so the phase ending the turn must supply its value separately. -/
theorem TurnKeep.env (h : TurnKeep P s t) (hP : P < 824) {T : Leaves} {k k' : Nat}
    (lt : k < P) (le : k ≤ k') (env : Env s T k') (tree : t.getMem 0x2008 = 0) : Env t T k := by
  refine env.keep le h.ports ?_ ?_ tree
  · intro p lo hi
    have := lists_lo' hP
    exact h.mem _ (turn_far hP lo (by omega) (by omega))
  · intro i _ ik hi off ho
    simp at ho
    exact h.frame hP hi (by omega) (by omega)

/-- The reserved space runs to the start of the next record list, even for the
last packed output whose containing word extends past STOP. -/
theorem TurnKeep.data (h : TurnKeep P s t) (hP : P < 824) (hi : i < 824) (ne : i ≠ P)
    {p : Word} (lo : (lists i).toNat ≤ p.toNat) (up : p.toNat + 8 ≤ outAt i + 8 * capacity i) :
    t.getMem p = s.getMem p := by
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have := lists_lo' hi
    exact h.mem p (turn_far hP (by omega) (by omega) (.inl (up.trans (out_before_lists lt hP))))
  · have := out_before_lists gt hi
    exact h.after hP (by omega)

theorem TurnKeep.own (h : TurnKeep P s t) (hP : P < 824) (hi : i < 824) (ne : i ≠ P)
    {c : Nat} (hc : c ≤ 2 * capacity i) (p : Word) (hp : Own i c p) :
    t.getMem p = s.getMem p := by
  rcases own_far hi hc hp with fr | ⟨lo, up⟩
  · have := lists_lo' hP
    exact h.mem p (turn_far hP (by omega) (by omega) (by omega))
  · have := out_eq i hi
    exact h.data hP hi ne lo (by omega)

theorem TurnKeep.node (h : TurnKeep P s t) (hP : P < 824) (hi : i < 824) (ne : i ≠ P)
    {es : List Ent} {lr : Nat → Ent → Nat × Nat} {c : Nat}
    (hc : c ≤ 2 * capacity i) (node : Node s i es lr c) : Node t i es lr c :=
  node_congr (h.own hP hi ne hc) node

theorem TurnKeep.cursor (h : TurnKeep P s t) (hP : P < 824) (hi : i < 824) (ne : i ≠ P)
    {l r : St} {n : Nat} {q : List (Nat × Nat)} (cur : Cursor s i l r n q) :
    Cursor t i l r n q :=
  cursor_congr (h.frame hP hi ne (by decide)) cur

theorem TurnKeep.read (h : TurnKeep P s t) (hP : P < 824) (hi : i < 824) (ne : i ≠ P)
    {n : Nat} (hn : n < capacity i) :
    TopBatch.read t (outAt i + 4 * n) = TopBatch.read s (outAt i + 4 * n) := by
  obtain ⟨al, al4, -, bound, -⟩ := out_facts i hi
  have := out_eq i hi
  refine read_keep (by omega) (by omega) (h.data hP hi ne ?_ ?_)
  · rw [TopBatch.small (by omega)]
    omega
  · rw [TopBatch.small (by omega)]
    omega

theorem TurnKeep.kid (h : TurnKeep P s t) (hP : P < 824) (hi : i < 824) (ne : i ≠ P)
    {es : List Ent} {lr : Nat → Ent → Nat × Nat} {c : Nat} {U : List Nat}
    (k : Kid s i es lr c U) : Kid t i es lr c U :=
  k.keep (h.own hP hi ne k.cap) (h.frame hP hi ne (by decide))
    (fun _ hn => h.read hP hi ne (lt_of_lt_of_le hn k.size))

/-- The active join's OUT shares an aligned word with the updated USED. Read
its own four bytes through `Filtered.words`, as for COMPLETE. -/
theorem Head.filtered {r : Nat} {b : Word} {xs : TopBatch.Items} (h : Head s P r)
    (hP : P < 824) (f : TopBatch.Filtered b s t (0x92000 + 64 * P) (outAt P) xs) :
    Head t P r := by
  have := lists_lo' hP
  have := out_eq P hP
  have same (n : Nat) (al : n % 4 = 0) (up : n ≤ 56) (ne : n ≠ 52) :
      TopBatch.read t (0x92000 + 64 * P + n) = TopBatch.read s (0x92000 + 64 * P + n) :=
    f.words _ ⟨by omega, by omega⟩ (by omega) (.inl (by omega))
  exact ⟨(same 44 rfl (by decide) (by decide)).trans h.comp,
    (same 48 rfl (by decide) (by decide)).trans h.out,
    (same 56 rfl (by decide) (by decide)).trans h.stop,
    (same 16 rfl (by decide) (by decide)).trans h.left⟩

/-- After filtering, the same slots back the surviving pointers. The current
list includes all fresh entries, but COMPLETE still ends at the old prefix. -/
theorem CombAt.filtered {T : Leaves} {F le re es : List Ent} {lx ly : Nat → Ent → Nat × Nat}
    {cx cy : Nat} {Lu Ru out : List Nat} {b : Word}
    (h : CombAt T P F le re lx ly cx cy Lu Ru s es out) (hP : 2 ≤ P) (hi : P < 412)
    (f : TopBatch.Filtered b s t (0x92000 + 64 * P) (outAt P) (itemsOf s P out)) :
    TurnKeep P s t ∧ Env t T (P - 1) ∧ compOf t P = (lists P).toNat + 32 * F.length ∧
      Kid t P es (joinLR P) (2 * capacity P) (loneB es out) := by
  have h8 : P < 824 := by omega
  have lo := lists_lo' h8
  have eq := out_eq P h8
  have head := h.head.filtered h8 f
  have keep := TurnKeep.filtered f (by simpa [itemsOf] using h.size)
  have tree : t.getMem 0x2008 = 0 := by
    have : (0x2008 : Word).toNat = 0x2008 := rfl
    exact (f.mem _ (by omega) (.inl (by omega))).trans h.env.tree
  have surv := survivors_of hi h.node le_rfl out h.idx
  have used := f.used
  rw [surv, List.length_map] at used
  refine ⟨keep, keep.env h8 (by omega) le_rfl h.env tree, ?_,
    ⟨node_congr ?_ h.node, le_rfl, ?_, ?_, by rw [← surv]; exact f.data,
      fun k hk => h.idx k (List.mem_filter.mp hk).1, (List.length_filter_le _ _).trans h.size⟩⟩
  · exact (frame_read t h8 (show 40 < 64 by decide) rfl 1 (by decide)
      (x := 0x92000 + 64 * P + 44) (by omega)).symm.trans head.comp
  · intro p hp
    have := own_far h8 le_rfl hp
    exact f.mem p (by omega) (.inl (by omega))
  · exact (frame_read t h8 (show 48 < 64 by decide) rfl 0 (by decide)
      (x := 0x92000 + 64 * P + 48) (by omega)).symm.trans head.out
  · exact (frame_read t h8 (show 48 < 64 by decide) rfl 1 (by decide)
      (x := 0x92000 + 64 * P + 52) (by omega)).symm.trans used

/-- Descend one frame after composing a complete turn from the earlier phases. -/
theorem TurnKeep.advance {H : Heap} {v : NodeB} (h : TurnKeep P s t) (hP : P < 824)
    (prev : FinishedFrames s H P) (here : FinishedFrame t P v) :
    FinishedFrames t (setH H P v) (P - 1) := by
  refine prev.advance ?_ ?_ (fun i lt hi _ ho => h.frame hP hi (by omega) ho)
    (fun _ lo => h.after hP lo)
  · rwa [setH, if_pos rfl]
  · intro i lt _
    rw [setH, if_neg (by omega)]

/-- Execute the filter at PC 351. The last join returns to the root search,
while every other join returns to seek on the preceding frame. -/
theorem CombAt.finish {im : Image} {b : Word} {T : Leaves} {F le re es : List Ent}
    {lx ly : Nat → Ent → Nat × Nat} {cx cy : Nat} {Lu Ru out : List Nat}
    (h : CombAt T P F le re lx ly cx cy Lu Ru s es out) (c : TopBatch.BatchImage im b)
    (pc : s.pc = TopCombine.loc b 351) (hP : 2 ≤ P) (hi : P < 412) (H : Heap) :
    ∃ t n, Steps im s n n t ∧ n ≤ 8 * capacity P + 10 ∧ TurnKeep P s t ∧
      Env t T (P - 1) ∧ t.getReg .x4 = addr (P - 1) ∧
      t.getReg .x7 = (if P = 2 then 2 else 1) ∧
      t.pc = (if P = 2 then TopCombine.loc b 318 else TopCombine.loc b 141) ∧
      FinishedFrame t P ⟨es, (H P).s, (H P).q, F.length, loneB es out⟩ := by
  obtain ⟨t, run, price, done, -, -⟩ := TopBatch.Next.finish c (h.ready hP hi) pc
  change TopBatch.Filtered (TopCombine.loc b 300) s t (0x92000 + 64 * P) (outAt P)
    (itemsOf s P out) at done
  obtain ⟨keep, env, comp, kid⟩ := h.filtered hP hi done
  have next : TopBatch.w (0x92000 + 64 * P - 64) = addr (P - 1) := by
    rw [addr_w (by omega)]
    exact congrArg _ (by omega)
  have root : addr (P - 1) = addr 1 ↔ P = 2 := by
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      rw [addr_nat' (by omega), addr_nat' (by decide)] at this
      omega
    · rintro rfl
      rfl
  have branch (x y : Word) : (if addr (P - 1) = addr 1 then x else y) =
      (if P = 2 then x else y) := by
    by_cases e : P = 2
    · rw [if_pos (root.mpr e), if_pos e]
    · rw [if_neg (mt root.mp e), if_neg e]
  refine ⟨t, _, run, price, keep, env, done.cursor.trans next, ?_, ?_, ?_⟩
  · rw [done.mode, next, h.env.root, branch, h.mode]
  · rw [done.pc, next, h.env.root, branch, TopBatch.combinePC, seek_pc]
  · refine ⟨?_, comp, ?_, fun bad => False.elim (by omega)⟩
    · rw [if_neg (by omega), if_neg (by omega)]
      exact kid
    · change F.length ≤ min (capacity P) es.length
      have := h.fcap
      have := h.pre.length_le
      omega

#print axioms CombAt.finish
#print axioms TurnKeep.advance
#print axioms CombAt.filtered
#print axioms TurnKeep.kid
#print axioms TurnKeep.env
#print axioms TurnKeep.saved

end Alias29.U2752.Top.Mem
