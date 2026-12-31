import HT3LaunchVisits2752
import HT3RootScan2752
import SignPathPads

/-! The signer's first parent seek, including the caller's input words,
empty count and history tables and all 36 path padding words. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open FirstEntry (Stored AboveRecord BelowHeap)
open LeafMark (Runs)
open Signer.Scan.PathWire (SamePads ZeroPads initial_zero same_of_range)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

private def CallerWord (x : Word) :=
  x.toNat < 0x2000 ∨ (0x6210 ≤ x.toNat ∧ x.toNat < 0x80000) ∨ 0xff6000 ≤ x.toNat

private theorem outside {x : Word} (keep : CallerWord x) : LeafAll.OutsideGroups .sign 0 x := by
  unfold CallerWord at keep
  unfold LeafAll.OutsideGroups LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers
    LeafAll.OutsideLoop LeafMark.Outside
  refine ⟨⟨by omega,by omega⟩,⟨⟨by omega,fun _ => by omega⟩,by omega⟩,by omega,by omega⟩

private theorem caller {x : Word}
    (word : Signer.Scan.StartupWord x ∨ (0x10000 ≤ x.toNat ∧ x.toNat < 0x40000)) :
    CallerWord x := by
  unfold CallerWord
  rcases word with (listed|hist|high)|count
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · unfold Signer.Scan.Bitmap.Region at hist
    omega
  · exact .inr (.inr high)
  · omega

/-- The actual return from the 412-leaf loop, and its continuation
through the first seek. The saved index also survives in the packet. -/
structure LeafReturn (sk : SecretKey) (h : Hash) (z w : MachineState) (n c : Nat) : Prop where
  index : w.getMem 0xb2008 = 0
  tree : w.getMem 0x2008 = 0
  trace : ∃ v t i j, LeafAll.Returned .sign h (sk.extractLsb' 128 128) v t ∧
    t.pc = 0x5818 ∧ Retained.Range h z t 0 389340 31165291 ∧
    Runs .sign h z t 31165291 88986556 380723 ∧ Runs .sign h t w i j 1 ∧
    31165291 + i = n ∧ 88986556 + j = c ∧ AboveRecord t w ∧ BelowHeap t w

/-- Start at the loaded image. The parent sees the untouched caller workspace
and zero path padding on the very run that supplies all the retained marks. -/
theorem loaded_signer_leaves (sk : SecretKey) (msg : Message) (h : Hash) :
    let z := initialState legacy2752 .sign (sk,msg)
    ∃ w i j, Runs .sign h z w i j 380724 ∧ i ≤ 31226469 ∧ j ≤ 89047881 ∧
      First sk h w ∧ Retained.Range h z w 0 389340 i ∧ Root.Workspace z w ∧
      SamePads z w ∧ ZeroPads w ∧ LeafReturn sk h z w i j := by
  intro z
  let s := Signer.Entry.treeState z
  obtain ⟨start,inv⟩ := Signer.Entry.start sk msg
  have key : readBuffer s 0 32 = sk := (Prod.mk.inj (show
    (readBuffer z 0 32,readBuffer z 48 32) = (sk,msg) from (Signer.Entry.initial sk msg).inputs)).1
  obtain ⟨v,entry,out⟩ := TopCall.signer.call inv.pc
  obtain ⟨t,r,leaves⟩ := LeafAll.tree .sign out.pc ((out.regs _ (by decide)).trans inv.index)
    (out.seed key) h
  have ret : t.pc = 0x5818 := by rw [leaves.pc,out.ra]; rfl
  obtain ⟨i,j,hi,hj,run⟩ := FirstEntry.exact_run_index TopCall.signer ret TopHash.signerLegacy
    Frames.signer_firstTip
  obtain ⟨u,path,here,store,above,below,tree,savedIndex⟩ := TreeLeaf.fixed_prefix
    (cost := ⟨i,j,1,1⟩)
    (P := fun u a => u.pc = 0x5c74 ∧ Stored t u a ∧ AboveRecord t u ∧ BelowHeap t u ∧
      u.getMem 0x2008 = t.getMem 0xb2008 ∧ u.getMem 0xb2008 = t.getMem 0xb2008) run h
  obtain ⟨w,k,scans,le,parent,done⟩ := FirstEntry.resume TopTwins.signerLegacy TopSeek.signer
    rfl here store
  have keep : ∀ x, CallerWord x → w.getMem x = z.getMem x := by
    intro x hx
    have cut : u.getMem x = t.getMem x := by
      unfold CallerWord at hx
      rcases hx with h|h|h
      · exact below _ (.inl h)
      · exact below _ (.inr (by omega))
      · exact above _ (by omega)
    refine (done.keep x ?_ ?_).trans (cut.trans ((leaves.frame x (outside hx)).trans
      ((out.frame x ?_ ?_).trans (congrFun inv.mem x))))
    all_goals rintro rfl; exact absurd hx (by unfold CallerWord; decide)
  have pads : SamePads z w := same_of_range fun x lo hi =>
    keep x (.inr (.inl (by omega)))
  obtain ⟨x,y,q,hx,hy,hq,same⟩ := payload_eq leaves (out.index.trans inv.index)
  have saved := (done.keep 0xb2000 (by decide) (by decide)).trans
    (store.link.trans (leaves.saved.1.trans (out.saved.trans inv.ret)))
  have loaded : First sk h w := by
    refine ⟨parent,done.stack.trans (store.stack.trans (leaves.stack.trans
      ((out.regs _ (by decide)).trans inv.base))),saved,v,t,u,x,y,q,leaves,hx,hy,hq,same,?_,done⟩
    rw [← same]
    exact store
  have enter : Retained.Range h z v 0 0 8 := Retained.skip (Retained.ordinary (start.trans entry))
    (by decide) (by
      intro a ha
      have high := ha.1
      refine (out.frame a ?_ ?_).trans (congrFun inv.mem a)
      all_goals rintro rfl; exact absurd high (by decide))
  have marks := enter.trans (Retained.tree leaves)
  have tip := marks.trans (Retained.skip ⟨j,1,path⟩ marks.bound above.bank)
  have all := tip.trans (Retained.skip (Retained.ordinary scans) tip.bound done.above.bank)
  have treeRun := LeafAll.join (LeafAll.steps (m := .sign) (h := h) (start.trans entry)) r
  have prefixRun := LeafAll.join (LeafAll.join treeRun path) (LeafAll.steps scans)
  have keptIndex := leaves.saved.2.trans (out.index.trans inv.index)
  have call : Runs .sign h t u i j 1 := path
  have after : Runs .sign h t w (i+k) (j+k) 1 := LeafAll.join call (LeafAll.steps scans)
  have low : BelowHeap t w := by
    intro x hx
    refine (done.keep x ?_ ?_).trans (below x hx) <;>
      rintro rfl <;> exact absurd hx (by decide)
  have high : AboveRecord t w := fun x hx => (done.above x hx).trans (above x hx)
  refine ⟨w,_,_,prefixRun,?_,?_,loaded,all,⟨loaded.stack,fun x hx => keep x (caller hx)⟩,
    pads,pads.zero (initial_zero (sk,msg)),
    (done.keep _ (by decide) (by decide)).trans (savedIndex.trans keptIndex),
    (done.keep _ (by decide) (by decide)).trans (tree.trans keptIndex),
    v,t,i+k,j+k,leaves,ret,marks,treeRun,after,?_,?_,high,low⟩
  · change 8 + 31165283 + i + k ≤ 31226469
    omega
  · change 8 + 88986548 + j + k ≤ 89047881
    omega
  · change 31165291 + (i+k) = 8 + 31165283 + i + k
    omega
  · change 88986556 + (j+k) = 8 + 88986548 + j + k
    omega

theorem loaded_signer_pads (sk : SecretKey) (msg : Message) (h : Hash) :
    let z := initialState legacy2752 .sign (sk,msg)
    ∃ w i j, Runs .sign h z w i j 380724 ∧ i ≤ 31226469 ∧ j ≤ 89047881 ∧
      First sk h w ∧ Retained.Range h z w 0 389340 i ∧ Root.Workspace z w ∧
      SamePads z w ∧ ZeroPads w := by
  obtain ⟨w,i,j,run,hi,hj,first,marks,space,pads,zero,_⟩ := loaded_signer_leaves sk msg h
  exact ⟨w,i,j,run,hi,hj,first,marks,space,pads,zero⟩

#print axioms loaded_signer_leaves
#print axioms loaded_signer_pads
end Alias29.U2752.HT3.Launch
