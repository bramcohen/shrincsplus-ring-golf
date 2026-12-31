import HT3LaunchBranchFields2752
import HT3LaunchUp2752
import TopSeekDescend

/-! Frame 128 takes its right branch, then frame 257 takes its left
branch. Both searches return to seek without a write or a HASH. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

variable {m : Mode} {h : Hash} {s u v : MachineState}
  {seed : BitVec 128} {ra sp : Word}

theorem FirstAscent.branch_fields (a : FirstAscent m h s u) (f : BranchFields s) :
    BranchFields u := by
  obtain ⟨_,_,insert,_,out⟩ := a.trace
  refine f.move (fun q lo hi n a b =>
    (out.keep q n).trans (insert.keep q lo hi a b)) ?_ (out.mode.trans f.mode.symm)
  exact (out.regs _ (by decide)).trans (insert.regs _ (by decide))

/-- The descent from frame 128 does not change any retained
mark. Both choices use the actual STEP and CUR values in memory. -/
structure NextTip (m : Mode) (h : Hash) (s v : MachineState) : Prop where
  pc : v.pc = seek m
  frame : v.getReg .x4 = addr 514
  mode : v.getReg .x7 = 0
  ref : v.getReg .x6 = 0x92040
  path : ∃ u, FirstAscent m h s u ∧ Steps m.image u 36 36 v ∧ Kept u v
  marks : ∀ q, Retained.Bank q → v.getMem q = s.getMem q

theorem FirstAscent.next_tip_frame (a : FirstAscent m h s u) (f : BranchFields s) :
    ∃ v, Steps m.image u 36 36 v ∧ NextTip m h s v ∧ Kept u v := by
  have c : CodeAt m.image (seek m) code := by
    cases m with
    | keygen => exact TopSeek.keygen
    | sign => exact TopSeek.signer
  have r := a.branch_fields f
  obtain ⟨t,down,pc,child,kept⟩ :=
    descend_child c a.pc a.frame (by rw [r.ref]; decide) r.mode
      (by unfold Span; decide) r.room128 r.left128 (by decide) a.step a.cursor
  have frame : t.getReg .x4 = addr 257 := child
  have n : BranchFields t := r.move (fun q _ _ _ _ _ => congrFun kept.mem q)
    (kept.regs _ (by decide)) (kept.regs _ (by decide))
  obtain ⟨v,desc,dest,leaf,last⟩ :=
    descend_child c pc frame (by rw [n.ref]; decide) n.mode
      (by unfold Span; decide) n.room257 n.left257 (by decide) n.step257 n.cursor257
  have same := kept.trans last
  exact ⟨v,down.trans desc,⟨dest,leaf,(last.regs _ (by decide)).trans n.mode,
    (last.regs _ (by decide)).trans n.ref,⟨u,a,down.trans desc,same⟩,
    fun q bank => (congrFun same.mem q).trans (a.marks q bank)⟩,same⟩

theorem FirstAscent.next_tip (a : FirstAscent m h s u) (f : BranchFields s) :
    ∃ v, Steps m.image u 36 36 v ∧ NextTip m h s v := by
  obtain ⟨v,path,out,_⟩ := a.next_tip_frame f
  exact ⟨v,path,out⟩

theorem Loaded.next_tip (r : Loaded m h seed ra sp s) :
    ∃ v k, Runs m h s v (205+k) (499+k) 2 ∧ k ≤ 22 ∧ NextTip m h s v := by
  obtain ⟨u,k,path,hk,up⟩ := r.first_ascent
  obtain ⟨v,down,out⟩ := up.next_tip r.branch_fields
  exact ⟨v,k,LeafAll.price_eq (LeafAll.join path (LeafAll.steps down))
    (by omega) (by omega) rfl,hk,out⟩

theorem keygen_next_tip (sk : SecretKey) (h : Hash) :
    let s := initialState images2752 .keygen sk
    ∃ t v i j, Runs .keygen h s v i j 380726 ∧ i ≤ 29276704 ∧ j ≤ 87097174 ∧
      Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
        (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) t ∧ NextTip .keygen h t v := by
  obtain ⟨t,i,j,front,hi,hj,loaded⟩ := keygen Signer.image Verifier.image sk h
  obtain ⟨v,k,path,le,out⟩ := loaded.next_tip
  exact ⟨t,v,_,_,LeafAll.join front path,by omega,by omega,loaded,out⟩

theorem signer_next_tip (sk : SecretKey) (msg : Message) (h : Hash) :
    let s := initialState legacy2752 .sign (sk,msg)
    ∃ t v i j, Runs .sign h s v i j 380726 ∧ i ≤ 31226696 ∧ j ≤ 89048402 ∧
      First sk h t ∧ NextTip .sign h t v ∧ Retained.Range h s v 0 389340 i := by
  obtain ⟨t,i,j,front,hi,hj,loaded,marks⟩ := loaded_signer_retained sk msg h
  obtain ⟨v,k,path,le,out⟩ := Loaded.next_tip loaded
  exact ⟨t,v,_,_,LeafAll.join front path,by omega,by omega,loaded,out,
    marks.trans (Retained.skip ⟨_,2,path⟩ marks.bound out.marks)⟩

#print axioms FirstAscent.next_tip_frame
#print axioms FirstAscent.next_tip
#print axioms Loaded.next_tip
#print axioms keygen_next_tip
#print axioms signer_next_tip
end Alias29.U2752.HT3.Launch
