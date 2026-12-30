import HT3Launch2752
import LeafRetainedReveal

/-! Carry the signer mark bank through the first tip query, record
insertion and the two empty scans. The visit witnesses start at the
actual call and end at the parent seek under one fixed HASH. -/

namespace Alias29.U2752.HT3
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open FirstEntry (words Stored Parent AboveRecord)
open LeafMark (Runs)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

variable {h : Hash} {s t u w : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem FirstEntry.Parent.above (post : Parent u w) : AboveRecord u w := by
  intro q hi
  apply post.keep <;> rintro rfl <;> exact absurd hi (by decide)

theorem FirstEntry.AboveRecord.bank (post : AboveRecord t u) :
    ∀ p, Retained.Bank p → u.getMem p = t.getMem p :=
  fun p hp => post p (le_trans (by decide) hp.1)

theorem FirstEntry.AboveRecord.kept (post : AboveRecord t u) : Retained.Kept t u :=
  Retained.Kept.of_frame post.bank

namespace Launch

/-- Recover the marks at the leaf return from the existing launch
witness. The two scans also preserve the bank from the record state
to the parent. The intervening tip is covered by `first_tip`. -/
theorem Loaded.mark_prefix (q : Loaded .sign h seed ra sp w) :
    ∃ s t u x y z, Retained.Range h s t 0 389340 31165283 ∧
      Source .sign h t 0 x ∧ Source .sign h t 1 y ∧ Source .sign h t 2 z ∧
      words t = payload x y z ∧
      Stored t u (h (TopHash.packet (payload x y z))) ∧ Parent u w ∧ Retained.Kept u w := by
  obtain ⟨s,t,u,x,y,z,leaves,a,b,c,packet,store,scans⟩ := q.trace
  exact ⟨s,t,u,x,y,z,Retained.tree leaves,a,b,c,packet,store,scans,scans.above.kept⟩

/-- The first tip and the scans split at the entry to twin search.
The HASH is charged only on the first segment. -/
theorem first_tip (h : Hash) (pc : t.pc = 0x5818) :
    ∃ u w i j k, Runs .sign h t u i j 1 ∧ i ≤ 61149 ∧ j ≤ 61296 ∧
      u.pc = 0x5c74 ∧ Stored t u (answer h t) ∧ AboveRecord t u ∧
      Steps Signer.image u k k w ∧ k ≤ 29 ∧ w.pc = seek .sign ∧ Parent u w := by
  obtain ⟨i,j,hi,hj,run⟩ := FirstEntry.exact_run_frame TopCall.signer pc TopHash.signerLegacy
    Frames.signer_firstTip
  obtain ⟨u,path,here,store,frame⟩ := TreeLeaf.fixed_prefix
    (cost := ⟨i,j,1,1⟩)
    (P := fun u a => u.pc = 0x5c74 ∧ Stored t u a ∧ AboveRecord t u) run h
  obtain ⟨w,k,scans,le,parent,done⟩ := FirstEntry.resume TopTwins.signerLegacy TopSeek.signer
    rfl here store
  exact ⟨u,w,i,j,k,path,hi,hj,here,store,frame,scans,le,parent,done⟩

/-- All mark values have a witness before the tip and at both later
boundaries. Counts refer to the same execution as the parent record. -/
theorem signer_retained {sk : SecretKey} (pc : s.pc = 0x5808) (zero : s.getReg .x11 = 0)
    (key : readBuffer s 0 32 = sk) (h : Hash) :
    ∃ w i j, Runs .sign h s w i j 380724 ∧ i ≤ 31226465 ∧ j ≤ 89047877 ∧
      Loaded .sign h (sk.extractLsb' 128 128) (s.getReg .x1) (s.getReg .x2) w ∧
      Retained.Range h s w 0 389340 i ∧
      ∃ t u a b k, 31165287 + a + k = i ∧ 88986552 + b + k = j ∧
        a ≤ 61149 ∧ b ≤ 61296 ∧ k ≤ 29 ∧
        Runs .sign h s t 31165287 88986552 380723 ∧ t.pc = 0x5818 ∧
        Retained.Range h s t 0 389340 31165287 ∧
        Runs .sign h t u a b 1 ∧ u.pc = 0x5c74 ∧ Stored t u (answer h t) ∧
        Retained.Range h s u 0 389340 (31165287+a) ∧
        Steps Signer.image u k k w ∧ Parent u w ∧ Retained.Kept t u ∧ Retained.Kept u w := by
  obtain ⟨v,entry,out⟩ := TopCall.signer.call pc
  obtain ⟨t,r,leaves⟩ := LeafAll.tree .sign out.pc ((out.regs _ (by decide)).trans zero)
    (out.seed key) h
  have ret : t.pc = 0x5818 := by rw [leaves.pc,out.ra]; rfl
  obtain ⟨u,w,i,j,k,path,hi,hj,here,store,frame,scans,le,parent,done⟩ := first_tip h ret
  obtain ⟨x,y,z,hx,hy,hz,same⟩ := payload_eq leaves (out.index.trans zero)
  have saved := (done.keep 0xb2000 (by decide) (by decide)).trans
    (store.link.trans (leaves.saved.1.trans out.saved))
  have loaded : Loaded .sign h (sk.extractLsb' 128 128) (s.getReg .x1) (s.getReg .x2) w := by
    refine ⟨parent,done.stack.trans (store.stack.trans (leaves.stack.trans
      (out.regs _ (by decide)))),saved,v,t,u,x,y,z,leaves,hx,hy,hz,same,?_,done⟩
    rw [← same]
    exact store
  have enter : Retained.Range h s v 0 0 4 := Retained.skip (Retained.ordinary entry)
    (by decide) (by
      intro a ha
      have high := ha.1
      apply out.frame <;> rintro rfl <;> exact absurd high (by decide))
  have marks := enter.trans (Retained.tree leaves)
  have tip := marks.trans (Retained.skip ⟨j,1,path⟩ marks.bound frame.bank)
  have all := tip.trans (Retained.skip (Retained.ordinary scans) tip.bound done.above.bank)
  have treeRun := LeafAll.join (LeafAll.steps (m := .sign) (h := h) entry) r
  have run := LeafAll.join (LeafAll.join treeRun path) (LeafAll.steps scans)
  refine ⟨w,_,_,run,?_,?_,loaded,all,t,u,i,j,k,rfl,rfl,hi,hj,le,treeRun,ret,marks,path,here,store,
    tip,scans,done,frame.kept,done.above.kept⟩
  · change 4 + 31165283 + i + k ≤ 31226465
    omega
  · change 4 + 88986548 + j + k ≤ 89047877
    omega

#print axioms Loaded.mark_prefix
#print axioms first_tip
#print axioms signer_retained
end Launch
end Alias29.U2752.HT3
