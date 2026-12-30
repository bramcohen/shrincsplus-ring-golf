import ReaderRoundCells2752

/-! Keep the actual recovery heap and selected indices. See ReaderRoundCells2752.md. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open SignerLog.HT3Clear (restricted returnedPC silentSim restrictedTrace)
open SignerLog.HT3Walk (liveCall liveBlocks InList Records source_mem listStart listEnd)
open Signer.SaveTop (source ptr)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000

open Alias29.U2752.HT3.Frames (capacity)

abbrev Selection := Option (Heap × Nat × Nat)

def SelectTerminal (z : MachineState) (o : Selection) : Prop :=
  (∃ x, TopCall.Terminal 0x5808 z x ∧ x.isSome = o.isSome) ∧
  TopCall.Saved z 0x1010 ∧ ∀ v, o = some v → SlotPair z v.1 v.2

def recoveryChoice (H : Heap) : Selection :=
  ((pairsB 1 (H 2).es (H 3).es (H 2).use (H 3).use).head?).map (fun p => (H,p))

variable {T : Leaves} {A H : Heap} {t : MachineState}

private theorem readPrep (s : MachineState) (p : Word) :
    TopCombine.read (TopBatch.prepared s) p = TopCombine.read s p := rfl

theorem recoverySlots (h : SignRootAt 0x5808 T A H t) :
    SimRun restricted t (pure (recoveryChoice H)) rootSteps (fun z o _ => SelectTerminal z o) := by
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
  have pick : recoveryChoice H = ((pairsB 1 (H 2).es (H 3).es L R).head?).map
      (fun p => (H,p)) := rfl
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
    exact ⟨⟨none,upc,rfl⟩,sv,fun _ e => nomatch e⟩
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
      rw [x29, TopCombine.ptr, readPrep, ← TopCombine.ptr, ptrL]
    have rgt : HT3.Root.right t j = TopBatch.w (ptrP 3 R[j]) := by
      unfold HT3.Root.right TopCombine.rp
      rw [rs, TopCombine.ptr, readPrep, ← TopCombine.ptr, ptrR]
    have al : HT3.Root.Aligned t i j := by
      unfold HT3.Root.Aligned
      rw [lft, rgt, TopBatch.small (by unfold ptrP; omega), TopBatch.small (by unfold ptrP; omega)]
      unfold ptrP
      omega
    obtain ⟨v, scan, keepV, pairV, modeV, term, saved⟩ := HT3.Root.offer liveBlocks.batch rdy fi al
    refine (SimRun.of_steps_val _ scan).conseq
      ((show 5 + TopCombine.pairCost _ i j ≤ _ from cost ▸ kb).trans (bound _ _ (by omega) (by omega))) ?_
    rintro z o c ⟨rfl, rfl, rfl⟩ -
    refine ⟨⟨_,term,rfl⟩,saved,?_⟩
    intro v' e
    cases Option.some.inj e
    exact ⟨pairV.left.trans lft,pairV.right.trans rgt,⟨t,keepV.mem,HeapRows.last h.fin⟩⟩

def retryChoice (T : Leaves) (x : Half) : OracleComp HashSpec Selection :=
  batchDown T 822 (retryHeap x) >>= fun H => pure (recoveryChoice H)

theorem retrySlots {x : Half} (h : SignRetryAt T x t) (idx : FirstIndices (.retry x)) :
    SimRun restricted t (retryChoice T x) retrySteps (fun z o _ => SelectTerminal z o) := by
  unfold retryChoice
  exact sign_bind_flat (h.down idx) fun _ _ _ hp _ => recoverySlots hp.1

#print axioms recoverySlots
#print axioms retrySlots
end Alias29.U2752.Top.Mem
