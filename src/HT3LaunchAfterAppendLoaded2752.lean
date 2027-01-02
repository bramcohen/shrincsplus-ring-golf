import HT3LaunchAfterAppend2752

/-! Both loader paths through two more fixed-HASH calls at the
frame 64 decision. The signer retains its complete mark range. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.HT3.Launch.Group (AfterAppend)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s : MachineState}
  {seed : BitVec 128} {ra sp : Word}

theorem Loaded.after_append64 (r : Loaded m h seed ra sp s) :
    ∃ x z t w k i j, Runs m h s w (1267+k+j) (3178+k+(j+294)) 15 ∧ k ≤ 30 ∧
      Runs m h s z (1267+k) (3178+k) 13 ∧ AfterAppend m h s x z t w i j := by
  obtain ⟨x,z,t,k,i,_,le,front,a⟩ := r.after_refill64
  obtain ⟨w,j,out⟩ := a.append r
  exact ⟨x,z,t,w,k,i,j,LeafAll.join front out.run,le,front,out⟩

theorem keygen_after_append64 (sg vf : Image) (sk : SecretKey) (h : Hash) :
    let s := initialState (submission Keygen.Image2752.image sg vf) .keygen sk
    ∃ t x z y w p q i j, Runs .keygen h s w (p+j) (q+(j+294)) 380739 ∧
      p ≤ 29277774 ∧ q ≤ 87099861 ∧ p+j ≤ 29278073 ∧ q+(j+294) ≤ 87100454 ∧
      Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
        (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) t ∧
      Runs .keygen h s z p q 380737 ∧ AfterAppend .keygen h t x z y w i j := by
  obtain ⟨t,_,_,front,hi,hj,r⟩ := keygen sg vf sk h
  obtain ⟨x,z,y,w,_,i,j,_,le,path,out⟩ := r.after_append64
  have bounds := out.cost
  have prior := LeafAll.join front path
  exact ⟨t,x,z,y,w,_,_,i,j,LeafAll.join prior out.run,by omega,by omega,by omega,by omega,r,prior,out⟩

theorem signer_after_append64 (kg vf : Image) (sk : SecretKey) (msg : Message) (h : Hash) :
    let s := initialState (submission kg Signer.image vf) .sign (sk,msg)
    ∃ t x z y w p q i j, Runs .sign h s w (p+j) (q+(j+294)) 380739 ∧
      p ≤ 31227766 ∧ q ≤ 89051089 ∧ p+j ≤ 31228065 ∧ q+(j+294) ≤ 89051682 ∧
      First sk h t ∧ Runs .sign h s z p q 380737 ∧ AfterAppend .sign h t x z y w i j ∧
      Retained.Range h s w 0 389340 (p+j) := by
  obtain ⟨t,_,_,front,hi,hj,r,marks⟩ := loaded_signer_retained sk msg h
  obtain ⟨x,z,y,w,_,i,j,_,le,path,out⟩ := Loaded.after_append64 r
  have bounds := out.cost
  have prior := LeafAll.join front path
  have saved := marks.trans (Retained.skip ⟨_,13,path⟩ marks.bound out.source.source.marks)
  exact ⟨t,x,z,y,w,_,_,i,j,LeafAll.join prior out.run,by omega,by omega,by omega,by omega,r,prior,out,
    saved.trans (Retained.skip ⟨_,2,out.run⟩ saved.bound out.marks)⟩

#print axioms Loaded.after_append64
#print axioms keygen_after_append64
#print axioms signer_after_append64
end Alias29.U2752.HT3.Launch
