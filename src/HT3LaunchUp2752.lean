import HT3LaunchInsertFrame2752
import HT3LaunchParentFields2752
import TopSeekZero

/-! Frame 256 has its first record. The returning child resumes a
STEP-zero draw, and the next seek starts on frame 128. -/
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

structure FirstAscent (m : Mode) (h : Hash) (s v : MachineState) : Prop where
  pc : v.pc = seek m
  frame : v.getReg .x4 = addr 128
  step : word v (addr 128) 24 = 1
  cursor : word v (addr 128) 28 = 0
  sibling : word v (addr 257) 0 = 0x48f7f8
  trace : ∃ u, FirstInsertion m h s u ∧ InsertFrame s u ∧
    Steps m.image u 21 21 v ∧ AfterZero (addr 128) u v
  marks : ∀ q, Retained.Bank q → v.getMem q = s.getMem q

theorem FirstInsertion.up_frame (r : FirstInsertion m h s u) (frame : InsertFrame s u)
    (fields : ParentFields s) :
    ∃ v, Steps m.image u 21 21 v ∧ FirstAscent m h s v ∧ AfterZero (addr 128) u v := by
  have c : Shared m.image (seek m) := by
    left
    cases m with
    | keygen => exact TopSeek.keygen
    | sign => exact TopSeek.signer
  have here : u.pc = loc (seek m) 18 := by rw [r.pc]; cases m <;> rfl
  have f := fields.move frame.keep
  obtain ⟨v,path,pc,out⟩ := c.zero_draw here frame.mode frame.parent f.step
    (by rw [frame.frame]; unfold Span; decide) (by unfold Span; decide)
    (by rw [frame.frame]; unfold Span; decide)
    (by rw [frame.frame,frame.start]; unfold Span; decide)
  refine ⟨v,path,⟨pc,out.frame,out.step,out.cursor,?_,⟨u,r,frame,path,out⟩,?_⟩,out⟩
  · rw [word,out.keep _ (by decide)]
    exact f.start
  · intro q bank
    exact (out.keep q (by rintro rfl; exact absurd bank.1 (by decide))).trans (r.marks q bank)

theorem FirstInsertion.up (r : FirstInsertion m h s u) (frame : InsertFrame s u)
    (fields : ParentFields s) :
    ∃ v, Steps m.image u 21 21 v ∧ FirstAscent m h s v := by
  obtain ⟨v,path,out,_⟩ := r.up_frame frame fields
  exact ⟨v,path,out⟩

theorem Loaded.first_ascent (r : Loaded m h seed ra sp s) :
    ∃ v k, Runs m h s v (169+k) (463+k) 2 ∧ k ≤ 22 ∧ FirstAscent m h s v := by
  obtain ⟨u,k,path,hk,insert,frame⟩ := r.first_insert_frame
  obtain ⟨v,up,out⟩ := insert.up frame r.parent_fields
  exact ⟨v,k,LeafAll.price_eq (LeafAll.join path (LeafAll.steps up))
    (by omega) (by omega) rfl,hk,out⟩

theorem keygen_ascent (sk : SecretKey) (h : Hash) :
    let s := initialState images2752 .keygen sk
    ∃ t v i j, Runs .keygen h s v i j 380726 ∧ i ≤ 29276668 ∧ j ≤ 87097138 ∧
      Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
        (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) t ∧ FirstAscent .keygen h t v := by
  obtain ⟨t,i,j,front,hi,hj,loaded⟩ := keygen Signer.image Verifier.image sk h
  obtain ⟨v,k,path,le,out⟩ := loaded.first_ascent
  exact ⟨t,v,_,_,LeafAll.join front path,by omega,by omega,loaded,out⟩

theorem signer_ascent (sk : SecretKey) (msg : Message) (h : Hash) :
    let s := initialState legacy2752 .sign (sk,msg)
    ∃ t v i j, Runs .sign h s v i j 380726 ∧ i ≤ 31226660 ∧ j ≤ 89048366 ∧
      First sk h t ∧ FirstAscent .sign h t v ∧ Retained.Range h s v 0 389340 i := by
  obtain ⟨t,i,j,front,hi,hj,loaded,marks⟩ := loaded_signer_retained sk msg h
  obtain ⟨v,k,path,le,out⟩ := Loaded.first_ascent loaded
  exact ⟨t,v,_,_,LeafAll.join front path,by omega,by omega,loaded,out,
    marks.trans (Retained.skip ⟨_,2,path⟩ marks.bound out.marks)⟩

#print axioms FirstInsertion.up_frame
#print axioms FirstInsertion.up
#print axioms Loaded.first_ascent
#print axioms keygen_ascent
#print axioms signer_ascent
end Alias29.U2752.HT3.Launch
