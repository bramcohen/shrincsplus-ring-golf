import SignLogHT3HeapStore2752
import SignLogHT3HeapStart2752
import Top2752RootLayout

/-! Signer version of Top2752RootReturn with the two record memberships.
See SignLogHT3HeapReturn2752 and SignLogHT3HeapCost2752. -/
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

structure Offer (b : Word) (E t : MachineState) (o : Option (Tree × Tree)) : Prop where
  kept : Kept E t
  stop : TopCall.Terminal b t (o.map (KeygenTie.narrow ∘ scanFull.pair))
  access : o.isSome → Lists t ∧ Records t ∧ InList t 2 (t.getReg .x17) ∧ InList t 3 (t.getReg .x18)
  pair_tree : ∀ a, o = some a → atPair t a

structure Exit (E t : MachineState) (o : Option (Tree × Tree)) : Prop where
  pc : t.pc = 0x1010
  kept : Kept E t
  hit : ∀ a, o = some a → t.getReg .x10 ≠ 0 ∧
    TopCall.pair t = KeygenTie.narrow (scanFull.pair a) ∧
    ∀ i, 2 ≤ i → i < 824 → Signer.SaveTop.Source (Signer.SaveTop.source t i)
  pair_tree : ∀ a, o = some a → atPair t a
  miss : o = none → t.getReg .x10 = 0

variable {E s t : MachineState} {im : Image} {b : Word} {T : Leaves}
  {A H : Heap} {o : Option (Tree × Tree)}

private theorem selected {j : Nat} {es : List Ent} {lr : Nat → Ent → Nat × Nat}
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

theorem State.offer (v : State b E T A 1 s H) (code : TopBatch.BatchImage im b) :
    ∃ t k, Steps im s k k t ∧ k ≤ 412807016 ∧ Offer b E t (rootPick H) := by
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
    exact ⟨keep,stop,by simp,fun _ h => by cases h⟩
  · have hi := pair.first.left
    have hj := pair.first.right
    obtain ⟨li,left,l⟩ := selected (.inl rfl) kl kept.mem hi (pair.left.trans (lay.left i hi))
    obtain ⟨ri,right,r⟩ := selected (.inr rfl) kr kept.mem hj (pair.right.trans (lay.right j hj))
    have st := store_final v.finished
    rw [rootPick,first_head lay.aligned pair.first]
    refine ⟨keep,?_,fun _ => ⟨Lists.congr kept.mem (store_lists st),
      Records.congr kept.mem (store_records st v.links),li,ri⟩,?_⟩
    · change TopCall.Terminal b t (some
        ((pickH H 9 2 ((H 2).use.getD i 0)).val.setWidth 128,
         (pickH H 9 3 ((H 3).use.getD j 0)).val.setWidth 128))
      rw [TopCall.Terminal]
      refine ⟨stop,fun retry => ?_,left,right,?_⟩
      · exact absurd (mode.symm.trans retry.1) (by decide)
      · rw [TopCall.pair,l,r,pickH_val,pickH_val]
    · rintro a ha
      cases ha
      have hl_idx : (H 2).use.getD i 0 < (H 2).es.length := by
        rw [List.getD_eq_getElem _ _ hi]
        exact kl.idx _ (List.getElem_mem hi)
      have hr_idx : (H 3).use.getD j 0 < (H 3).es.length := by
        rw [List.getD_eq_getElem _ _ hj]
        exact kr.idx _ (List.getElem_mem hj)
      refine ⟨?_, ?_⟩
      · rw [pair.left.trans (lay.left i hi)]
        exact atTree_congr kept.mem (atPickH st v.links (by decide) (by decide) (by decide) hl_idx)
      · rw [pair.right.trans (lay.right j hj)]
        exact atTree_congr kept.mem (atPickH st v.links (by decide) (by decide) (by decide) hr_idx)

theorem Offer.finish (v : Offer b E s o) (code : TopCall.Code im b) :
    ∃ t k, Steps im s k k t ∧ k ≤ 10 ∧ Exit E t o := by
  obtain ⟨t,k,path,bound,out⟩ := code.finish v.stop v.kept.saved
  refine ⟨t,k,path,bound,out.pc.trans rfl,
    v.kept.move (out.regs _ (by decide)) (out.regs _ (by decide))
      (fun p _ => getMem_of_mem out.mem p),?_,?_,?_⟩
  · rintro a rfl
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
  · rintro a rfl
    exact atPair_congr out.mem (out.regs .x17 (by decide)) (out.regs .x18 (by decide))
      (v.pair_tree a rfl)
  · intro miss
    subst o
    exact out.flag

#print axioms State.offer
#print axioms Offer.finish
end Alias29.U2752.Top.Mem.SignerHeap
