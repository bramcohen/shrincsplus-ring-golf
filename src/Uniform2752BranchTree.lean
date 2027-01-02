import Uniform2752BranchChains
import LeafTreeRun

/-!
# Per-branch HT3 leaf tree

The `Seg` counterparts of `LeafAll.run` (one leaf), `LeafAll.leaves`, `LeafAll.group`,
`LeafAll.part` and `LeafAll.tree`: all 447 PRF calls, 35 conversions and 412 leaves, from the
shared prologue to the return through `x1`, with exactly the costs of `LeafAll.tree`
(`treeSteps`, `treeCycles`, 380,723 blocks). The h-free structures `Outcome0`, `Finished0`,
`Group0`, `Part0`, `Groups0` and `Returned0` are their `LeafAll` namesakes with the value fields
(chain values, exports, PRF answers under one `h`) dropped. The PRF answers stay existential.
-/
set_option autoImplicit false

namespace Alias29.U2752.Branch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.KeygenPath (Seg)
open Alias29.U2752.LeafMark
open Alias29.U2752.LeafAll (AtChain Entry OutsideLeaf leafRegs leafSteps leafCycles digits
  digit_range afterPC OutsideLeaves ordinarySteps ordinaryCycles extra groupSteps groupCycles
  groupCalls groupRegs CoeffEntry Converted convert prologue prf_at OutsideGroups partSteps
  partCycles partBlocks treeSteps treeCycles tree_prices)
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

variable {m : Mode} {s t : MachineState} {g j : Nat} {seed : BitVec 128}

/-! ### One leaf (LeafAllRun) -/

/-- `LeafAll.Outcome` over `Via0`. -/
structure Outcome0 (m : Mode) (s t : MachineState) (g j : Nat) : Prop where
  start : Entry m s g j
  pc : t.pc = nextPC m g j (s.getReg .x1)
  regs : RegsPreserved leafRegs s t
  frame : ∀ p, OutsideLeaf m (12*g+j) p → t.getMem p = s.getMem p
  trace : ∃ u v, Via0 m (12*g+j) (digits g) 0 u v ∧ Dispatched m v t g j

private theorem separate {f : Nat} (hf : f < 412) {p : Word} (far : OutsideLeaf m f p)
    (i : Nat) (hi : i < 9) : p ≠ triples f + BitVec.ofNat 64 (8*i) := by
  have out := far.2
  apply ne_of_apply_ne BitVec.toNat
  rw [BitVec.toNat_add, LeafMark.triples_nat hf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
    (show 8*i < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- `LeafAll.run`, per branch: one leaf, 923 blocks. -/
theorem leafSeg (e : Entry m s g j) (hj : j < LeafMark.size g) :
    Seg m.image s (leafSteps m g j) (leafCycles m g j) 923 (fun t => Outcome0 m s t g j) := by
  have hf : 12*g+j < 412 := by unfold LeafMark.size at hj; omega
  obtain ⟨u, seed, pc, digit, ends, ptr, regs, mem⟩ := leaf_start m e.pc e.leaf
  have first : AtChain m u (12*g+j) (digits g) 0 := by
    refine ⟨pc, ⟨?_,?_,?_,?_,?_⟩, ?_, ends, digit, ptr⟩
    · exact (regs _ (by cases m <;> decide)).trans e.ports.mode
    · exact (regs _ (by cases m <;> decide)).trans e.ports.input
    · exact (regs _ (by cases m <;> decide)).trans e.ports.len
    · exact (regs _ (by cases m <;> decide)).trans e.ports.output
    · exact (regs _ (by cases m <;> decide)).trans e.ports.radix
    · exact (regs _ (by cases m <;> decide)).trans e.top
  refine (Seg.steps_then seed ((allChainsSeg first hf (digit_range g).1
    (digit_range g).2).then_steps (k := exitCost g j) (c := exitCost g j)
      fun v ⟨path, exit⟩ => ?_)).cast (by unfold leafSteps; omega) (by unfold leafCycles; omega) rfl
  have kept : RegsPreserved (.x28 :: LeafAll.loopRegs) s v :=
    regs.trans path.regs (by cases m <;> decide) (by decide)
  obtain ⟨t, finish, out⟩ := dispatch (m := m) exit.pc exit.ends hj
    ((kept _ (by decide)).trans e.dst) ((kept _ (by decide)).trans e.leaf)
    ((kept _ (by decide)).trans e.count) ((kept _ (by decide)).trans e.offset)
  refine ⟨t, finish, e, ?_, kept.trans out.regs (by decide) (by decide), ?_, u, v, path, out⟩
  · rw [out.pc, kept .x1 (by decide)]
  · intro p hp
    exact (out.output.frame p (separate hf hp)).trans ((path.frame p hp.1).trans (mem p))

theorem Outcome0.ports (q : Outcome0 m s t g j) : Ports t :=
  ⟨(q.regs _ (by decide)).trans q.start.ports.mode,
    (q.regs _ (by decide)).trans q.start.ports.input,
    (q.regs _ (by decide)).trans q.start.ports.len,
    (q.regs _ (by decide)).trans q.start.ports.output,
    (q.regs _ (by decide)).trans q.start.ports.radix⟩

theorem Outcome0.next_leaf (q : Outcome0 m s t g j) (more : j+1 < LeafMark.size g) :
    Entry m t g (j+1) := by
  obtain ⟨_,_,_,out⟩ := q.trace
  exact ⟨q.pc.trans (if_pos more), q.ports, (q.regs _ (by decide)).trans q.start.top, out.dst,
    out.leaf, (q.regs _ (by decide)).trans q.start.count, out.withinGroup⟩

/-! ### The leaves of a group (LeafAllLeaves) -/

/-- `LeafAll.Finished` without `exports`. -/
structure Finished0 (m : Mode) (s t : MachineState) (g j : Nat) : Prop where
  pc : t.pc = afterPC m g (s.getReg .x1)
  dst : t.getReg .x3 = triples (12*g+LeafMark.size g)
  leaf : t.getReg .x4 = BitVec.ofNat 64 (12*g+LeafMark.size g)
  ports : Ports t
  regs : RegsPreserved leafRegs s t
  frame : ∀ p, OutsideLeaves m g j p → t.getMem p = s.getMem p

private theorem last_leaf (q : Outcome0 m s t g j) (last : j+1 = LeafMark.size g) :
    Finished0 m s t g j := by
  obtain ⟨_,_,_,out⟩ := q.trace
  have eq : 12*g+LeafMark.size g = 12*g+j+1 := by omega
  refine ⟨q.pc.trans (if_neg (by omega)), by rw [eq, out.dst], by rw [eq, out.leaf],
    q.ports, q.regs, ?_⟩
  intro p hp
  apply q.frame p
  exact ⟨hp.1, by rw [← eq]; exact hp.2⟩

private theorem combine {u : MachineState} (q : Outcome0 m s u g j) (hj : j < LeafMark.size g)
    (r : Finished0 m u t g (j+1)) : Finished0 m s t g j := by
  refine ⟨by rw [r.pc, q.regs .x1 (by decide)], r.dst, r.leaf, r.ports,
    fun x hx => (r.regs x hx).trans (q.regs x hx), ?_⟩
  intro p hp
  have far := hp.2
  exact (r.frame p ⟨hp.1, by omega⟩).trans (q.frame p ⟨hp.1, by omega⟩)

/-- `LeafAll.leaves`, per branch. -/
theorem leavesSeg (n : Nat) (cur : Entry m s g j) (stop : j+(n+1) = LeafMark.size g) :
    Seg m.image s (ordinarySteps m g * (n+1) + extra g)
      (ordinaryCycles m g * (n+1) + extra g) (923*(n+1)) (fun t => Finished0 m s t g j) := by
  induction n generalizing s j with
  | zero =>
    have tailCost : exitCost g j = 22 + extra g := by
      rw [exitCost, if_neg (show ¬j+1 < LeafMark.size g by omega), extra]
      split <;> rfl
    refine ((leafSeg cur (by omega)).mono fun t q => last_leaf q stop).cast ?_ ?_ rfl
    · rw [leafSteps, tailCost, ordinarySteps, Nat.mul_one]
      exact (Nat.add_assoc _ _ _).symm
    · rw [leafCycles, tailCost, ordinaryCycles, Nat.mul_one]
      exact (Nat.add_assoc _ _ _).symm
  | succ n ih =>
    have more : j+1 < LeafMark.size g := by omega
    have a : leafSteps m g j = ordinarySteps m g := by
      rw [leafSteps, exitCost, if_pos more]; rfl
    have b : leafCycles m g j = ordinaryCycles m g := by
      rw [leafCycles, exitCost, if_pos more]; rfl
    refine ((leafSeg cur (by omega)).trans fun u q =>
      (ih (q.next_leaf more) (by omega)).mono fun t r => combine q (by omega) r).cast ?_ ?_ ?_
    · rw [a, Nat.mul_succ _ (n+1)]
      omega
    · rw [b, Nat.mul_succ _ (n+1)]
      omega
    · omega

/-! ### One group (LeafAllGroup, LeafGroupFrame) -/

/-- `LeafAll.Group` without `exports`. -/
structure Group0 (m : Mode) (s t : MachineState) (g : Nat) : Prop where
  pc : t.pc = afterPC m g (s.getReg .x1)
  dst : t.getReg .x3 = triples (12*g+LeafMark.size g)
  leaf : t.getReg .x4 = BitVec.ofNat 64 (12*g+LeafMark.size g)
  ports : Ports t
  regs : RegsPreserved groupRegs s t
  frame : ∀ p, LeafPoly.OutsideCoeffs p → OutsideLeaves m g 0 p → t.getMem p = s.getMem p
  trace : ∃ u, Converted m s u g ∧ Finished0 m u t g 0

/-- `LeafAll.group`, per branch. -/
theorem groupSeg (entry : CoeffEntry m s g) (hg : g < 35) :
    Seg m.image s (groupSteps m g) (groupCycles m g) (groupCalls g)
      (fun t => Group0 m s t g) := by
  obtain ⟨u, setup, q⟩ := convert entry
  have pos : 0 < LeafMark.size g := by unfold LeafMark.size; omega
  have count : LeafMark.size g - 1 + 1 = LeafMark.size g := by omega
  have path := leavesSeg (LeafMark.size g - 1) q.first (by omega)
  rw [count] at path
  exact Seg.steps_then setup (path.mono fun t finish =>
    ⟨by rw [finish.pc, q.regs .x1 (by decide)], finish.dst, finish.leaf, finish.ports,
      q.regs.trans finish.regs (by decide) (by decide),
      fun p ha hb => (finish.frame p hb).trans (q.frame p ha), u, q, finish⟩)

theorem Group0.next (q : Group0 m s t g) (hg : g < 34) :
    t.pc = m.group ∧ t.getReg .x3 = triples (12*(g+1)) ∧
      t.getReg .x4 = BitVec.ofNat 64 (12*(g+1)) := by
  rw [q.pc, afterPC, if_pos hg, q.dst, q.leaf, full_size hg, Nat.mul_succ]
  exact ⟨rfl,rfl,rfl⟩

theorem Group0.ret (q : Group0 m s t 34) :
    t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x3 = triples 412 ∧ t.getReg .x4 = 412 :=
  ⟨q.pc,q.dst,q.leaf⟩

private theorem frame_low (q : Group0 m s t g) (a : Word)
    (ha : a.toNat < 0x2000 ∨ a.toNat = 0x2008) : t.getMem a = s.getMem a := by
  apply q.frame
  · unfold LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers
    exact ⟨by omega, by omega⟩
  · unfold OutsideLeaves LeafAll.OutsideLoop LeafMark.Outside
    exact ⟨⟨⟨by omega, fun _ => ⟨by omega, by omega⟩⟩, by omega⟩, by omega⟩

theorem Group0.tree (q : Group0 m s t g) : t.getMem 0x2008 = s.getMem 0x2008 :=
  frame_low q _ (by decide)

theorem Group0.keep_seed (q : Group0 m s t g) (sk : TreeLeaf.Seed s seed) :
    TreeLeaf.Seed t seed :=
  ⟨(frame_low q _ (by decide)).trans sk.lo, (frame_low q _ (by decide)).trans sk.hi⟩

theorem Group0.ready {answers : List (BitVec 256)} (q : Group0 m s t g)
    (entry : TreeLeaf.Coefficients (prologue m) s g answers) (hg : g < 34) :
    TreeLeaf.Ready (prologue m) t (g+1) := by
  obtain ⟨pc, dst, leaf⟩ := q.next hg
  have groupPC : m.group = prologue m + 28 := by cases m <;> rfl
  exact ⟨pc.trans groupPC, dst, leaf, q.ports.mode, q.ports.input, q.ports.len,
    q.ports.radix, q.tree.trans entry.tree⟩

/-! ### PRF and group, and the group loop (LeafTreeTrace, LeafTreeRun) -/

/-- `LeafAll.Part` without its two `Runs` fields; the PRF answers are existential. -/
structure Part0 (m : Mode) (seed : BitVec 128) (g : Nat) (s u t : MachineState) : Prop where
  bound : g < 35
  ready : TreeLeaf.Ready (prologue m) s g
  key : TreeLeaf.Seed s seed
  entry : ∃ answers, TreeLeaf.Coefficients (prologue m) u g answers
  kept : TreeLeaf.Preserved s u g
  result : Group0 m u t g

variable {u : MachineState}

theorem Part0.next (q : Part0 m seed g s u t) (next : g < 34) :
    TreeLeaf.Ready (prologue m) t (g+1) ∧ TreeLeaf.Seed t seed := by
  have low : u.getMem 16 = s.getMem 16 := q.kept.frame _ (by decide) (Or.inl (by decide))
  have high : u.getMem 24 = s.getMem 24 := q.kept.frame _ (by decide) (Or.inl (by decide))
  obtain ⟨_, entry⟩ := q.entry
  exact ⟨q.result.ready entry next, q.result.keep_seed ⟨low.trans q.key.lo, high.trans q.key.hi⟩⟩

theorem Part0.frame (q : Part0 m seed g s u t) (p : Word) (hp : OutsideGroups m g p) :
    t.getMem p = s.getMem p := by
  have hg := q.bound
  have limit : 12*g + LeafMark.size g ≤ 412 := by unfold LeafMark.size; omega
  have frame := hp.2.2.2
  have data := hp.2.1.1.1
  have neq := hp.2.2.1
  have buf := hp.1.1
  unfold LeafPoly.OutsideAnswers at buf
  have len : TreeLeaf.calls g ≤ 13 := by unfold TreeLeaf.calls TreeLeaf.size; omega
  exact (q.result.frame p hp.1 ⟨hp.2.1, by omega⟩).trans (q.kept.frame p (by omega) (by omega))

theorem Part0.control (q : Part0 m seed g s u t) :
    t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x2 = s.getReg .x2 :=
  ⟨(q.result.regs _ (by decide)).trans q.kept.link,
   (q.result.regs _ (by decide)).trans q.kept.stack⟩

/-- `LeafAll.part`, per branch: the PRF calls of one group (as a `SimRun`), then the group. -/
theorem partSeg (ready : TreeLeaf.Ready (prologue m) s g) (hg : g < 35)
    (sk : TreeLeaf.Seed s seed) :
    Seg m.image s (partSteps m g) (partCycles m g) (partBlocks g)
      (fun t => ∃ u, Part0 m seed g s u t) := by
  have prf := Seg.of_sim (P := fun u as => TreeLeaf.Coefficients (prologue m) u g as ∧
      TreeLeaf.Preserved s u g)
    ((TreeLeaf.run_group (prf_at m) ready hg sk).conseq le_rfl fun _ _ _ ⟨c, p, e⟩ _ => by
      subst e; exact ⟨⟨c, p⟩, rfl, rfl, rfl⟩)
  exact prf.trans fun u ⟨as, entry, kept⟩ =>
    (groupSeg (CoeffEntry.of_prf entry) hg).mono fun t r => ⟨u, hg, ready, sk, ⟨as, entry⟩, kept, r⟩

/-- `LeafAll.Groups` over `Part0`. -/
inductive Groups0 (m : Mode) (seed : BitVec 128) : Nat → MachineState → MachineState → Prop
  | last {s u t : MachineState} (q : Part0 m seed 34 s u t) : Groups0 m seed 34 s t
  | next {g : Nat} {s u v t : MachineState} (hg : g < 34) (q : Part0 m seed g s u v)
      (rest : Groups0 m seed (g+1) v t) : Groups0 m seed g s t

theorem Groups0.frame (path : Groups0 m seed g s t) (p : Word) (hp : OutsideGroups m g p) :
    t.getMem p = s.getMem p := by
  induction path with
  | last q => exact q.frame p hp
  | next _ q _ ih =>
    have frame := hp.2.2.2
    exact (ih ⟨hp.1,hp.2.1,hp.2.2.1,by omega⟩).trans (q.frame p hp)

theorem Groups0.control (path : Groups0 m seed g s t) :
    t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x2 = s.getReg .x2 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x3 = triples 412 ∧ t.getReg .x4 = 412 := by
  induction path with
  | last q =>
    obtain ⟨pc, dst, leaf⟩ := q.result.ret
    rw [q.kept.link] at pc
    exact ⟨q.control.1,q.control.2,pc,dst,leaf⟩
  | next _ q _ ih =>
    obtain ⟨link, stack, pc, dst, leaf⟩ := ih
    rw [q.control.1] at pc
    exact ⟨link.trans q.control.1, stack.trans q.control.2, pc, dst, leaf⟩

private theorem groupsSeg (ready : TreeLeaf.Ready (prologue m) s g)
    (sk : TreeLeaf.Seed s seed) (n : Nat) (stop : g+n = 34) :
    Seg m.image s (Fold.total (partSteps m) g (n+1))
      (Fold.total (partCycles m) g (n+1)) (Fold.total partBlocks g (n+1))
      (fun t => Groups0 m seed g s t) := by
  induction n generalizing s g with
  | zero =>
    rw [Nat.add_zero] at stop
    subst g
    exact ((partSeg ready (by decide) sk).mono fun t ⟨_, q⟩ => .last q).cast
      (by rw [Fold.total.eq_2, Fold.total.eq_1, Nat.add_zero])
      (by rw [Fold.total.eq_2, Fold.total.eq_1, Nat.add_zero])
      (by rw [Fold.total.eq_2, Fold.total.eq_1, Nat.add_zero])
  | succ n ih =>
    have more : g < 34 := by omega
    refine ((partSeg ready (by omega) sk).trans fun v ⟨_, q⟩ => ?_).cast
      (Fold.total.eq_2 _ _ _).symm (Fold.total.eq_2 _ _ _).symm (Fold.total.eq_2 _ _ _).symm
    obtain ⟨r, k⟩ := q.next more
    exact (ih r k (by omega)).mono fun t path => .next more q path

/-- `LeafAll.Returned` without `trace`. -/
structure Returned0 (m : Mode) (s t : MachineState) : Prop where
  pc : t.pc = s.getReg .x1 &&& ~~~1#64
  link : t.getReg .x1 = s.getReg .x1
  stack : t.getReg .x2 = s.getReg .x2
  dst : t.getReg .x3 = triples 412
  leaf : t.getReg .x4 = 412
  frame : ∀ p, OutsideGroups m 0 p → t.getMem p = s.getMem p

/-- `LeafAll.tree`, per branch: the whole leaf subroutine with its exact cost. -/
theorem treeSeg (m : Mode) (pc : s.pc = prologue m) (index : s.getReg .x11 = 0)
    (key : s.getMem 24 ++ s.getMem 16 = seed) :
    Seg m.image s (treeSteps m) (treeCycles m) 380723 (fun t => Returned0 m s t) := by
  obtain ⟨u, setup, ready, regs, mem⟩ := TreeLeaf.start (prf_at m) pc index
  have sk : TreeLeaf.Seed u seed := TreeLeaf.Seed.of_words
    (by rw [mem _ (by decide), mem _ (by decide), key])
  obtain ⟨a,b,c⟩ := tree_prices m
  refine (Seg.steps_then setup ((groupsSeg ready sk 34 rfl).mono fun t path => ?_)).cast a b c
  obtain ⟨link, stack, ret, dst, leaf⟩ := path.control
  rw [regs .x1 (by decide)] at ret
  refine ⟨ret, link.trans (regs _ (by decide)), stack.trans (regs _ (by decide)), dst, leaf, ?_⟩
  intro p hp
  exact (path.frame p hp).trans (mem p (by rintro rfl; exact hp.2.2.1 rfl))

theorem Returned0.saved (q : Returned0 m s t) :
    t.getMem 0xb2000 = s.getMem 0xb2000 ∧ t.getMem 0xb2008 = s.getMem 0xb2008 := by
  constructor <;> apply q.frame <;>
    unfold OutsideGroups LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers LeafAll.OutsideLoop
      LeafMark.Outside <;>
    exact ⟨⟨by decide, by decide⟩, ⟨⟨by decide, fun _ => by decide⟩, by decide⟩,
      by decide, by decide⟩

end Alias29.U2752.Branch
