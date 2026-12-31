import Top2752ScanDown
import HT3RootReturn2752
import HT3FinalLists2752
import Top2752KeygenTie

/-!
# The root pick of the retry pass

Status: proves that after the last join of the retry pass the machine simulates
`pure (rootPick H)`: it reaches the terminal offer state for the first agreeing pair of the two
usable lists at frames 2 and 3, or the miss label when there is none, with the saved link kept and
no HASH.

Definitions. `rootSteps`: the largest cost of the root scan, `(8 * cap 3 + 6) * cap 2 + 6`, with
the two usable lists at their capacities.

Statements.
* `pairs_head`, `pairs_none`: the head of `pairsB` is the row-major first pair of usable indices
  whose labels agree, or none when no pair agrees.
* `RootAt.ready`: `RootAt` gives `HT3.Root.Ready` with the two usable lists of frames 2 and 3,
  and the combine search tests label agreement at frame 1 (`match_iff`).
* `root_pick`: from `RootAt`, a SimRun of `pure (rootPick H)` within `rootSteps` ending in
  `TopCall.Terminal 0x1148 z ((rootPick H).map (KeygenTie.narrow ∘ scanFull.pair))` and
  `Saved z 0x1020`,
  with a cost of zero blocks.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

/-! ### The head of `pairsB` -/

theorem pairs_head (L R : List Nat) (f : Nat → Nat → Bool) {i j : Nat} (hi : i < L.length)
    (hj : j < R.length)
    (rows : ∀ a (ha : a < i) c (hc : c < R.length), f (L[a]'(by omega)) R[c] = false)
    (cols : ∀ c (hc : c < j), f L[i] (R[c]'(by omega)) = false) (hit : f L[i] R[j] = true) :
    (L.flatMap fun x => (R.filter fun y => f x y).map fun y => (x, y)).head? =
      some (L[i], R[j]) := by
  have eL : L = L.take i ++ L[i] :: L.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have eR : R = R.take j ++ R[j] :: R.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have nilL : (L.take i).flatMap (fun x => (R.filter fun y => f x y).map fun y => (x, y)) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_take]
    rw [List.length_take] at ha
    simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_true]
    intro y hy
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hy
    exact rows a (by omega) c hc
  have nilR : (R.take j).filter (fun y => f L[i] y) = [] := by
    rw [List.filter_eq_nil_iff]
    intro y hy
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hy
    rw [List.getElem_take]
    rw [List.length_take] at hc
    simpa using cols c (by omega)
  conv_lhs => rw [eL]
  rw [List.flatMap_append, nilL, List.nil_append, List.flatMap_cons]
  conv_lhs => rw [eR]
  rw [List.filter_append, nilR, List.nil_append, List.filter_cons_of_pos hit]
  rfl

theorem pairs_none (L R : List Nat) (f : Nat → Nat → Bool)
    (miss : ∀ a (ha : a < L.length) c (hc : c < R.length), f L[a] R[c] = false) :
    (L.flatMap fun x => (R.filter fun y => f x y).map fun y => (x, y)).head? = none := by
  rw [List.head?_eq_none_iff, List.flatMap_eq_nil_iff]
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
  simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_true]
  intro y hy
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hy
  exact miss a ha c hc

/-! ### The two usable lists as the root input -/

variable {T : Leaves} {A H : Heap} {t : MachineState}

private theorem rd (s : MachineState) (n : Nat) :
    TopCombine.read s (TopBatch.w n) = TopBatch.w (TopBatch.read s n) :=
  TopBatch.word_read s n

private theorem w_add (n k : Nat) : TopBatch.w n + BitVec.ofNat 64 k = TopBatch.w (n + k) :=
  bv_ofNat_add _ _

private theorem prep_read (s : MachineState) (n : Nat) :
    TopBatch.read (TopBatch.prepared s) n = TopBatch.read s n := rfl

private theorem prep_cread (s : MachineState) (p : Word) :
    TopCombine.read (TopBatch.prepared s) p = TopCombine.read s p := rfl

/-- The used list of a finished child as list data. -/
theorem kid_data {s : MachineState} {j : Nat} (hj : j < 824) {es : List Ent}
    {lr : Nat → Ent → Nat × Nat} {c : Nat} {U : List Nat} (k : Kid s j es lr c U) :
    HT3.Last.ListData s (outAt j) U.length := by
  obtain ⟨A1, A2, A3, A4, -⟩ := out_facts j hj
  have W := wideL j hj
  have bd := k.node.bound
  have cp := k.cap
  have sz := k.size
  refine ⟨A2, by omega, fun i hi => ?_⟩
  show TopBatch.read s (outAt j + 4 * i) % 8 = 0 ∧ TopBatch.read s (outAt j + 4 * i) + 32 ≤ 2^24
  rw [out_get _ _ i k.list (by simpa using hi), List.getElem_map]
  have lt := k.idx _ (List.getElem_mem hi)
  unfold ptrP
  omega

/-- The pointer at entry `i` of a used list. -/
theorem kid_ptr {s : MachineState} {j : Nat} (_hj : j < 824) {es : List Ent}
    {lr : Nat → Ent → Nat × Nat} {c : Nat} {U : List Nat} (k : Kid s j es lr c U) {i : Nat}
    (hi : i < U.length) :
    TopCombine.ptr s (TopCombine.addr (TopBatch.w (outAt j)) i) = TopBatch.w (ptrP j U[i]) := by
  rw [HT3.Last.pointer, out_get _ _ i k.list (by simpa using hi), List.getElem_map]

/-- The label word of a used entry. -/
theorem kid_label {s : MachineState} {j : Nat} (hj : j < 824) {es : List Ent}
    {lr : Nat → Ent → Nat × Nat} {c : Nat} {U : List Nat} (k : Kid s j es lr c U) {i : Nat}
    (hi : i < U.length) :
    TopCombine.read s (TopCombine.ptr s (TopCombine.addr (TopBatch.w (outAt j)) i) + 24) =
      TopBatch.w ((atE es U[i]).toNat % 2^120 % HT3.Frames.modulus (j / 2)) := by
  have lt := k.idx _ (List.getElem_mem hi)
  have bd := k.node.bound
  have cp := k.cap
  have A1 := (out_facts j hj).1
  have W := wideL j hj
  rw [kid_ptr hj k hi, show TopBatch.w (ptrP j U[i]) + 24 = TopBatch.w (ptrP j U[i] + 24) from
    w_add _ _, rd,
    show ptrP j U[i] + 24 = (lists j).toNat + 32 * U[i] + 24 + 4 * 0 by unfold ptrP; omega,
    read_rec s (by omega) A1 (by decide) rfl 0 (by decide), show (24#64 : Word) = 24 from rfl,
    (k.node.slots _ lt).label, atE,
    List.getD_eq_getElem _ _ lt, HT3.Frames.modulus, if_pos (by omega)]
  rfl

theorem frame2 : (addr 1 + 16 : Word) = TopBatch.w (0x92000 + 64 * 1 + 16) := by
  rw [addr_w (by decide)]; exact w_add _ _

/-- The facts of `RootAt` that the root scan reads. -/
structure RootIn (t : MachineState) (H : Heap) : Prop where
  child : TopCombine.child t = TopBatch.w (0x92000 + 64 * 2)
  left : Kid t 2 (H 2).es (joinLR 2) (2 * capacity 2) (H 2).use
  right : Kid t 3 (H 3).es (joinLR 3) (2 * capacity 3) (H 3).use

theorem RootAt.input {b : Word} (h : RootAt b T A H t) : RootIn t H := by
  have st := h.env.statics 1 le_rfl le_rfl (by decide)
  have f2 := h.fin 2 (by decide) (by decide)
  have f3 := h.fin 3 (by decide) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [TopCombine.child, h.frame, frame2, rd,
      frame_read t (j := 1) (by decide) (show 16 < 64 by decide) rfl 0 (by decide) rfl, st.left,
      if_pos (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, addr_nat' (by decide)]
    rfl
  · simpa using f2.kid
  · simpa using f3.kid

/-- The words the combine search reads at the root. -/
theorem RootIn.words (h : RootIn t H) :
    (TopBatch.prepared t).getReg .x28 = TopBatch.w (0x92000 + 64 * 2) ∧
    (TopBatch.prepared t).getReg .x29 = TopBatch.w (outAt 2) ∧
    (TopBatch.prepared t).getReg .x30 = TopBatch.w (outAt 2 + 4 * (H 2).use.length) ∧
    TopCombine.rightStart (TopBatch.prepared t) = TopBatch.w (outAt 3) ∧
    TopCombine.rightEnd (TopBatch.prepared t) = TopBatch.w (outAt 3 + 4 * (H 3).use.length) := by
  have x28 : (TopBatch.prepared t).getReg .x28 = TopBatch.w (0x92000 + 64 * 2) := by
    simp only [TopBatch.prepared, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne,
      ne_eq, reduceCtorEq, not_false_eq_true]
    exact h.child
  refine ⟨x28, ?_, ?_, ?_, ?_⟩
  · simp only [TopBatch.prepared, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne,
      ne_eq, reduceCtorEq, not_false_eq_true]
    rw [h.child, show TopBatch.w (0x92000 + 64 * 2) + 48 = TopBatch.w (0x92000 + 64 * 2 + 48)
      from w_add _ _, rd, frame_read t (j := 2) (by decide) (show 48 < 64 by decide) rfl 0
      (by decide) rfl, h.left.out]
  · simp only [TopBatch.prepared, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne,
      ne_eq, reduceCtorEq, not_false_eq_true]
    rw [h.child, show TopBatch.w (0x92000 + 64 * 2) + 52 = TopBatch.w (0x92000 + 64 * 2 + 48 + 4 * 1)
      from w_add _ _, rd, frame_read t (j := 2) (by decide) (show 48 < 64 by decide) rfl 1
      (by decide) rfl, h.left.used]
  · rw [TopCombine.rightStart, x28, show TopBatch.w (0x92000 + 64 * 2) + 112 =
      TopBatch.w (0x92000 + 64 * 3 + 48) from w_add _ _, prep_cread, rd,
      frame_read t (j := 3) (by decide) (show 48 < 64 by decide) rfl 0 (by decide) rfl,
      h.right.out]
  · rw [TopCombine.rightEnd, x28, show TopBatch.w (0x92000 + 64 * 2) + 116 =
      TopBatch.w (0x92000 + 64 * 3 + 48 + 4 * 1) from w_add _ _, prep_cread, rd,
      frame_read t (j := 3) (by decide) (show 48 < 64 by decide) rfl 1 (by decide) rfl,
      h.right.used]

theorem RootIn.lists (h : RootIn t H) :
    TopCombine.Lists (TopBatch.prepared t) (H 2).use.length (H 3).use.length := by
  obtain ⟨x28, x29, x30, rs, re⟩ := h.words
  have dl := HT3.Last.ListData.range (s := TopBatch.prepared t) ⟨(kid_data (by decide) h.left).1,
    (kid_data (by decide) h.left).2, fun i hi => by
      rw [prep_read]; exact (kid_data (by decide) h.left).3 i hi⟩
  have dr := HT3.Last.ListData.range (s := TopBatch.prepared t) ⟨(kid_data (by decide) h.right).1,
    (kid_data (by decide) h.right).2, fun i hi => by
      rw [prep_read]; exact (kid_data (by decide) h.right).3 i hi⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [x28, TopCombine.span, TopBatch.small (by decide)]
    decide
  · rw [x29, x30]; exact dl.1
  · rw [rs, re]; exact dr.1

/-- The combine search compares the labels of frame 1. -/
theorem RootIn.match_iff (h : RootIn t H) {i j : Nat} (hi : i < (H 2).use.length)
    (hj : j < (H 3).use.length) :
    TopCombine.Match (TopBatch.prepared t) i j ↔
      agree 1 (atE (H 2).es (H 2).use[i]) (atE (H 3).es (H 3).use[j]) = true := by
  obtain ⟨-, x29, -, rs, -⟩ := h.words
  have ml : (2 : Nat) / 2 = 1 := rfl
  have mr : (3 : Nat) / 2 = 1 := rfl
  have kl := kid_label (by decide) h.left hi
  have kr := kid_label (by decide) h.right hj
  rw [ml] at kl
  rw [mr] at kr
  have mpos : 0 < HT3.Frames.modulus 1 := by decide
  have msmall : HT3.Frames.modulus 1 ≤ 2^24 := by decide
  have a1 := Nat.mod_lt ((atE (H 2).es (H 2).use[i]).toNat % 2^120) mpos
  have a2 := Nat.mod_lt ((atE (H 3).es (H 3).use[j]).toNat % 2^120) mpos
  unfold TopCombine.Match TopCombine.lp TopCombine.rp
  rw [x29, rs, TopCombine.ptr, TopCombine.ptr, prep_cread, prep_cread, prep_cread, prep_cread,
    ← TopCombine.ptr, ← TopCombine.ptr, kl, kr, agree, beq_iff_eq]
  constructor
  · intro q
    have := congrArg BitVec.toNat q
    rwa [TopBatch.small (by omega), TopBatch.small (by omega)] at this
  · intro q
    rw [show modulus 1 = HT3.Frames.modulus 1 from rfl] at q
    rw [q]

/-- `RootAt` is the root scan's ready state. -/
theorem RootAt.ready {b : Word} (h : RootAt b T A H t) :
    HT3.Root.Ready t b 0x1020 (H 2).use.length (H 3).use.length :=
  ⟨by rw [h.pc, TopBatch.combinePC], by rw [h.frame, h.env.root],
    ⟨by rw [h.frame, TopCombine.span, addr_nat' (by decide)]; decide, h.input.lists⟩, h.saved⟩

/-! ### The run -/

def rootSteps : Nat := (8 * capacity 3 + 6) * capacity 2 + 6

theorem pick_up (H : Heap) (j i : Nat) (hj : j < 412) :
    (pickH H 9 j i).val = atE (H j).es i := by
  unfold pickH
  rw [if_neg (by omega)]
  rfl

theorem node_at {t u : MachineState} {r : Reg} {p : Word} {md l rr tw : Nat} {e : Ent}
    (hr : u.getReg r = p) (mem : u.mem = t.mem) (h : Slot t p md e l rr tw) :
    TopCall.node u r = e.v.setWidth 128 := by
  rw [TopCall.node, hr, MachineState.getMem, MachineState.getMem, mem, ← MachineState.getMem,
    ← MachineState.getMem, h.lo, h.hi, cut]

theorem root_pick (h : RootAt 0x1148 T A H t) :
    SimRun Keygen.Image2752.image t (pure (rootPick H)) rootSteps (fun z o c =>
      TopCall.Terminal 0x1148 z (o.map (KeygenTie.narrow ∘ scanFull.pair)) ∧
      TopCall.Saved z 0x1020 ∧
      c.blocks = 0 ∧ Fair c) := by
  have rdy := h.ready
  have inp := h.input
  have sz2 := inp.left.size
  have sz3 := inp.right.size
  have bound : ∀ m n, m ≤ capacity 2 → n ≤ capacity 3 → (8 * n + 6) * m + 6 ≤ rootSteps := by
    intro m n hm hn
    unfold rootSteps
    exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) hm) _
  set L := (H 2).use
  set R := (H 3).use
  let f : Nat → Nat → Bool := fun x y => agree 1 (atE (H 2).es x) (atE (H 3).es y)
  have hM : ∀ i j (hi : i < L.length) (hj : j < R.length),
      TopCombine.Match (TopBatch.prepared t) i j ↔ f L[i] R[j] = true :=
    fun i j hi hj => inp.match_iff hi hj
  have pick : rootPick H = ((pairsB 1 (H 2).es (H 3).es L R).head?).map fun p =>
      (pickH H 9 2 p.1, pickH H 9 3 p.2) := rfl
  obtain ⟨u, k, run, kb, keep, mode, exit⟩ :=
    TopBatch.combine_root TopBatch.keygen_batch
      (rdy.pc.trans (TopBatch.combinePC _).symm) rdy.root rdy.children
  rcases exit with ⟨nr, cost, pc⟩ | ⟨i, j, pair, cost, pc⟩
  · have hn : (pairsB 1 (H 2).es (H 3).es L R).head? = Option.none :=
      pairs_none L R f fun a ha c hc => Bool.eq_false_iff.mpr fun q =>
        nr a ha c hc ((hM a c ha hc).mpr q)
    have upc : u.pc = (0x1148 : Word) + 0x5e0 := by
      rw [pc, TopBatch.miss, TopBatch.atPC, TopCombine.loc, BitVec.add_assoc]; rfl
    have sv := rdy.saved_after keep
    rw [pick, hn]
    refine (SimRun.of_steps_val _ run).conseq (kb.trans (bound _ _ (by omega) (by omega))) ?_
    rintro z o c ⟨rfl, rfl, rfl⟩ -
    exact ⟨upc, sv, rfl, fair_steps run⟩
  · have fi := pair.first
    have hi := fi.left
    have hj := fi.right
    have hh : (pairsB 1 (H 2).es (H 3).es L R).head? = some (L[i], R[j]) :=
      pairs_head L R f hi hj
        (fun a ha c hc => Bool.eq_false_iff.mpr fun q =>
          fi.rows a ha c hc ((hM a c (by omega) hc).mpr q))
        (fun c hc => Bool.eq_false_iff.mpr fun q =>
          fi.cols c hc ((hM i c hi (by omega)).mpr q))
        ((hM i j hi hj).mp fi.hit)
    rw [pick, hh]
    have ptrL := kid_ptr (by decide) inp.left hi
    have ptrR := kid_ptr (by decide) inp.right hj
    have li := inp.left.idx _ (List.getElem_mem hi)
    have rj := inp.right.idx _ (List.getElem_mem hj)
    have bl := inp.left.node.bound
    have br := inp.right.node.bound
    have cl := inp.left.cap
    have cr := inp.right.cap
    have A2 := (out_facts 2 (by decide)).1
    have A3 := (out_facts 3 (by decide)).1
    have W2 := wideL 2 (by decide)
    have W3 := wideL 3 (by decide)
    obtain ⟨-, x29, -, rs, -⟩ := inp.words
    have lft : HT3.Root.left t i = TopBatch.w (ptrP 2 L[i]) := by
      unfold HT3.Root.left TopCombine.lp
      rw [x29, TopCombine.ptr, prep_cread, ← TopCombine.ptr, ptrL]
    have rgt : HT3.Root.right t j = TopBatch.w (ptrP 3 R[j]) := by
      unfold HT3.Root.right TopCombine.rp
      rw [rs, TopCombine.ptr, prep_cread, ← TopCombine.ptr, ptrR]
    have al : HT3.Root.Aligned t i j := by
      unfold HT3.Root.Aligned
      rw [lft, rgt, TopBatch.small (by unfold ptrP; omega), TopBatch.small (by unfold ptrP; omega)]
      unfold ptrP
      omega
    obtain ⟨v, scan, keepV, pairV, modeV, term, saved⟩ := HT3.Root.offer TopBatch.keygen_batch rdy fi al
    refine (SimRun.of_steps_val _ scan).conseq
      ((show 5 + TopCombine.pairCost _ i j ≤ _ from cost ▸ kb).trans (bound _ _ (by omega) (by omega))) ?_
    rintro z o c ⟨rfl, rfl, rfl⟩ -
    refine ⟨?_, saved, rfl, fair_steps scan⟩
    obtain ⟨tpc, tm, f17, f18, tp⟩ := term
    refine ⟨tpc, tm, f17, f18, tp.trans ?_⟩
    have p17 : (HT3.Root.chosen t i j).getReg .x17 = slotAt 2 L[i] := by
      simp only [HT3.Root.chosen, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne,
        ne_eq, reduceCtorEq, not_false_eq_true]
      rw [lft]; rfl
    have p18 : (HT3.Root.chosen t i j).getReg .x18 = slotAt 3 R[j] := by
      simp only [HT3.Root.chosen, MachineState.getReg_setReg_eq]
      rw [rgt]; rfl
    simp only
    rw [TopCall.pair,
      node_at (t := t) p17 rfl (inp.left.node.slots _ li),
      node_at (t := t) p18 rfl (inp.right.node.slots _ rj)]
    simp only [scanFull, Function.comp_apply, KeygenTie.narrow, pick_up H 2 _ (by decide),
      pick_up H 3 _ (by decide), atE,
      List.getD_eq_getElem _ _ li, List.getD_eq_getElem _ _ rj]

#print axioms pairs_head
#print axioms pairs_none
#print axioms RootAt.input
#print axioms RootIn.lists
#print axioms RootIn.match_iff
#print axioms RootAt.ready
#print axioms root_pick

end Alias29.U2752.Top.Mem
