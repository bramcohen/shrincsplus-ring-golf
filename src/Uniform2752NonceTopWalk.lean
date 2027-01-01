import Uniform2752NonceTopFirst
import SignLogHT3HeapWalk2752

/-! See ReaderTopWalk2752. -/
namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Frames (addr lists capacity)
open SignerLog.HT3Walk (InList Lists Records readable)
open RootSearch (layout rootPick_none_iff first_head)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000

structure TreeOffer (b : Word) (E t : MachineState) (o : Option (Tree × Tree)) : Prop
    extends Offer b E t o where
  trees : ∀ a, o = some a → atPair t a

structure TreeExit (E t : MachineState) (o : Option (Tree × Tree)) : Prop
    extends Exit E t o where
  trees : ∀ a, o = some a → atPair t a

variable {E s t : MachineState} {im : Image} {b : Word} {T : Leaves}
  {A H : Heap} {o : Option (Tree × Tree)}

private theorem treeSelected {j : Nat} {es : List Ent} {lr : Nat → Ent → Nat × Nat}
    {c : Nat} {U : List Nat} (hj : j = 2 ∨ j = 3) (kid : Kid s j es lr c U)
    (mem : t.mem = s.mem) {r : Reg} {i : Nat} (hi : i < U.length)
    (ptr : t.getReg r = slotAt j (U.getD i 0)) :
    InList t j (t.getReg r) ∧ TopCall.Fits (t.getReg r) ∧
      TopCall.node t r = (atE es (U.getD i 0)).setWidth 128 := by
  obtain ⟨_,ok,_,room,top⟩ := kid_row (P := 1) (by decide) hj kid i hi
  rw [List.getD_eq_getElem _ _ hi] at ptr ⊢
  refine ⟨?_,?_,?_⟩
  · rw [ptr]
    exact slot_in (node_congr (fun _ _ => getMem_of_mem mem _) kid.node) (by omega) kid.cap ok
  · have al := (out_facts j (by omega)).1
    have num : (slotAt j U[i]).toNat = ptrP j U[i] :=
      TopBatch.small (n := ptrP j U[i]) (by omega)
    apply TopCall.fits_of_bounds
    · rw [ptr,num,ptrP]; omega
    · rw [ptr,num]; unfold MEMORY_BYTES; omega
  · rw [atE,List.getD_eq_getElem _ _ ok]
    exact node_slot ptr (slot_congr (fun _ _ => getMem_of_mem mem _) (kid.node.slots _ ok))

theorem State.offerTrees (v : State b E T A 1 s H) (code : TopBatch.BatchImage im b) :
    ∃ t k, Steps im s k k t ∧ k ≤ 412807016 ∧ TreeOffer b E t (rootPick H) := by
  have kl := (v.finished 2 (by decide) (by decide)).kid
  have kr := (v.finished 3 (by decide) (by decide)).kid
  have lay := RootSearch.layout (H := H) v.frame (v.env.statics 1 le_rfl le_rfl (by decide)) kl kr
  have pc : s.pc = TopCombine.loc b 318 := v.pc
  obtain ⟨t,k,path,bound,kept,mode,result⟩ := TopBatch.combine_root code
    (pc.trans (TopBatch.combinePC _).symm) (v.frame.trans v.env.root.symm) lay.children
  have cap : (8 * capacity 3 + 6) * capacity 2 + 6 = 412807016 := by decide +kernel
  have keep := v.kept.move (kept.regs _ (by decide)) (kept.regs _ (by decide))
    (fun p _ => getMem_of_mem kept.mem p)
  refine ⟨t,k,path,?_,?_⟩
  · rw [← cap]
    exact bound.trans (Nat.add_le_add_right (Nat.mul_le_mul
      (Nat.add_le_add_right (Nat.mul_le_mul_left 8 kr.size) 6) kl.size) 6)
  rcases result with ⟨miss,_,stop⟩ | ⟨i,j,pair,_,stop⟩
  · rw [(rootPick_none_iff lay.aligned).mpr miss]
    rw [TopBatch.miss,TopBatch.atPC,TopCombine.loc,BitVec.add_assoc] at stop
    exact ⟨⟨keep,stop,by simp⟩,by simp⟩
  · have hi := pair.first.left
    have hj := pair.first.right
    obtain ⟨li,left,l⟩ := treeSelected (.inl rfl) kl kept.mem hi (pair.left.trans (lay.left i hi))
    obtain ⟨ri,right,r⟩ := treeSelected (.inr rfl) kr kept.mem hj (pair.right.trans (lay.right j hj))
    have st := store_final v.finished
    rw [rootPick,first_head lay.aligned pair.first]
    have boundL : (H 2).use.getD i 0 < (H 2).es.length := by
      rw [List.getD_eq_getElem _ _ hi]
      exact kl.idx _ (List.getElem_mem hi)
    have boundR : (H 3).use.getD j 0 < (H 3).es.length := by
      rw [List.getD_eq_getElem _ _ hj]
      exact kr.idx _ (List.getElem_mem hj)
    have lt := atPickH (f := 9) (j := 2) st v.links le_rfl (by decide) (by decide) boundL
    have rt := atPickH (f := 9) (j := 3) st v.links (by decide) (by decide) (by decide) boundR
    have trees : atPair t (pickH H 9 2 ((H 2).use.getD i 0),pickH H 9 3 ((H 3).use.getD j 0)) := by
      rw [atPair,pair.left.trans (lay.left i hi),pair.right.trans (lay.right j hj)]
      exact ⟨tree_mem (getMem_of_mem kept.mem) lt,tree_mem (getMem_of_mem kept.mem) rt⟩
    refine ⟨⟨keep,?_,fun _ => ⟨Lists.congr kept.mem (store_lists st),
      Records.congr kept.mem (store_records st v.links),li,ri⟩⟩,?_⟩
    rotate_left
    · intro a ha
      cases ha
      exact trees
    change TopCall.Terminal b t (some
      ((pickH H 9 2 ((H 2).use.getD i 0)).val.setWidth 128,
       (pickH H 9 3 ((H 3).use.getD j 0)).val.setWidth 128))
    rw [TopCall.Terminal]
    refine ⟨stop,fun retry => ?_,left,right,?_⟩
    · exact absurd (mode.symm.trans retry.1) (by decide)
    · rw [TopCall.pair,l,r,pickH_val,pickH_val]

theorem TreeOffer.finish (v : TreeOffer b E s o) (code : TopCall.Code im b) :
    ∃ t k, Steps im s k k t ∧ k ≤ 10 ∧ TreeExit E t o := by
  obtain ⟨t,k,path,bound,out⟩ := code.finish v.stop v.kept.saved
  refine ⟨t,k,path,bound,?_,fun a h => (v.trees a h).move (getMem_of_mem out.mem)
    (out.regs _ (by decide)) (out.regs _ (by decide))⟩
  refine ⟨out.pc.trans rfl,
    v.kept.move (out.regs _ (by decide)) (out.regs _ (by decide))
      (fun p _ => getMem_of_mem out.mem p),?_⟩
  rintro a rfl
  obtain ⟨ls,rs,li,ri⟩ := v.access rfl
  have left := out.regs .x17 (by decide)
  have right := out.regs .x18 (by decide)
  refine ⟨?_,?_,readable (Lists.congr out.mem ls) (Records.congr out.mem rs) ?_ ?_⟩
  · rw [out.flag]; change (1 : Word) ≠ 0; decide
  · have eq : TopCall.pair t = TopCall.pair s := by
      simp only [TopCall.pair,TopCall.node,left,right,MachineState.getMem,out.mem]
    exact eq.trans v.stop.2.2.2.2
  · rw [left]; simpa only [InList,SignerLog.HT3Walk.listStart,SignerLog.HT3Walk.listEnd,
      MachineState.getMem,out.mem] using li
  · rw [right]; simpa only [InList,SignerLog.HT3Walk.listStart,SignerLog.HT3Walk.listEnd,
      MachineState.getMem,out.mem] using ri

variable {x : Half}

theorem rootExitTrees (v : State b E T A 1 s H)
    (code : HT3.Matched.Blocks im b) (rc : TopCall.Code im b) :
    SimRun im s (pure (rootPick H)) 412807026 (fun t o _ => TreeExit E t o) := by
  obtain ⟨t,k,path,bound,offer⟩ := v.offerTrees code.batch
  obtain ⟨u,n,last,le,done⟩ := offer.finish rc
  refine (SimRun.of_steps_val _ (path.trans last)).conseq (by omega) ?_
  rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
  exact done

theorem recoverTrees (v : State b E T (retryHeap x) 823 s (retryHeap x))
    (code : HT3.Matched.Blocks im b) (rc : TopCall.Code im b) :
    SimRun im s (recover T x) (budget 822 + 412807026) (fun t o _ => TreeExit E t o) := by
  have down := State.down code 822 le_rfl v
  change SimRun im s (batchDown T 822 (retryHeap x) >>= fun G => pure (rootPick G)) _ _
  refine (SimRun.bind down (ideal₂ := fun G => pure (rootPick G)) (m₂ := 412807026)
    (P₂ := fun _ _ _ t o _ => TreeExit E t o)
    (fun _ _ _ ready _ => rootExitTrees ready code rc)).conseq le_rfl ?_
  rintro _ _ _ ⟨_,_,_,_,_,_,done,_,_⟩ _
  exact done

theorem walkTrees (code : HT3.Matched.Blocks im b) (rc : TopCall.Code im b)
    (start : Start b E T s) :
    SimRun im s (fullPass T) walkBudget (fun t o _ => TreeExit E t o) := by
  unfold fullPass
  have beginRun := first_trees code rc T start.seek
  refine (SimRun.bind beginRun (m₂ := budget 822 + 412807026)
    (P₂ := fun _ _ _ t o _ => TreeExit E t o) ?_).conseq le_rfl ?_
  · rintro t outcome _ ⟨ro,extra⟩ _
    rcases outcome with ⟨a,c⟩|x
    · obtain ⟨_,regs,mem,terminal⟩ := ro
      have offer : TreeOffer b E t (some (a,c)) :=
        ⟨⟨start.kept.fill regs mem,terminal,fun _ => extra.1⟩,by
          intro u eq
          cases eq
          exact extra.2⟩
      obtain ⟨u,k,path,bound,done⟩ := offer.finish rc
      refine (SimRun.of_steps_val _ path).conseq (bound.trans (le_trans (by decide : 10 ≤ 412807026) (Nat.le_add_left _ _))) ?_
      rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
      exact done
    · exact recoverTrees (retry_start start.kept start.last start.outs ro extra) code rc
  · rintro _ _ _ ⟨_,_,_,_,_,_,done,_,_⟩ _
    exact done

#print axioms treeSelected
#print axioms State.offerTrees
#print axioms TreeOffer.finish
#print axioms rootExitTrees
#print axioms recoverTrees
#print axioms walkTrees
end Alias29.U2752.Top.Mem.SignerHeap
