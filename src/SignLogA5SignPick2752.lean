import SignLogA5SignDown2752
import Top2752ScanRetryField

/-! Signer specialization of the Top2752 scan. See SignLogA5FullPass2752.md. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false
open SignerLog.HT3Clear (restricted restrict_code)
open SignerLog.HT3Walk (liveCall liveBlocks)
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000

variable {T : Leaves} {A H : Heap} {t : MachineState}

private theorem rd (s : MachineState) (n : Nat) :
    TopCombine.read s (TopBatch.w n) = TopBatch.w (TopBatch.read s n) :=
  TopBatch.word_read s n

private theorem prep_cread (s : MachineState) (p : Word) :
    TopCombine.read (TopBatch.prepared s) p = TopCombine.read s p := rfl

theorem SignRootAt.input {b : Word} (h : SignRootAt b T A H t) : RootIn t H := by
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

/-- `SignRootAt` is the root scan's ready state. -/
theorem SignRootAt.ready {b : Word} (h : SignRootAt b T A H t) :
    HT3.Root.Ready t b 0x1010 (H 2).use.length (H 3).use.length :=
  ⟨by rw [h.pc, TopBatch.combinePC], by rw [h.frame, h.env.root],
    ⟨by rw [h.frame, TopCombine.span, addr_nat' (by decide)]; decide, h.input.lists⟩, h.saved⟩
theorem sign_root_pick (h : SignRootAt 0x5808 T A H t) :
    SimRun restricted t (pure (rootPick H)) rootSteps (fun z o c =>
      TopCall.Terminal 0x5808 z (o.map (KeygenTie.narrow ∘ scanFull.pair)) ∧
      TopCall.Saved z 0x1010 ∧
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
    TopBatch.combine_root liveBlocks.batch
      (rdy.pc.trans (TopBatch.combinePC _).symm) rdy.root rdy.children
  rcases exit with ⟨nr, cost, pc⟩ | ⟨i, j, pair, cost, pc⟩
  · have hn : (pairsB 1 (H 2).es (H 3).es L R).head? = Option.none :=
      pairs_none L R f fun a ha c hc => Bool.eq_false_iff.mpr fun q =>
        nr a ha c hc ((hM a c ha hc).mpr q)
    have upc : u.pc = (0x5808 : Word) + 0x5e0 := by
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
    obtain ⟨v, scan, keepV, pairV, modeV, term, saved⟩ := HT3.Root.offer liveBlocks.batch rdy fi al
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


#print axioms SignRootAt.input
#print axioms SignRootAt.ready
#print axioms sign_root_pick
end Alias29.U2752.Top.Mem
