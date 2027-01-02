import HT3LaunchRefillMatch2752

/-! The two loaders reach a pair at 256 or the next group at 520.
Only the image being run matters for these prefixes. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.HT3.Launch.Group (AfterRefill prepare_label)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s : MachineState}
  {seed : BitVec 128} {ra sp : Word}

theorem Loaded.after_refill64 (r : Loaded m h seed ra sp s) :
    ∃ x z t k i, Runs m h s t (1267+k+i) (3178+k+(i+147)) 14 ∧ k ≤ 30 ∧
      Runs m h s z (1267+k) (3178+k) 13 ∧ AfterRefill m h s x z t i := by
  obtain ⟨x,z,k,front,le,ready,zero⟩ := prepare_label r
  obtain ⟨t,i,out⟩ := ready.after_refill r zero
  exact ⟨x,z,t,k,i,LeafAll.join front out.run,le,front,out⟩

theorem keygen_after_refill64 (sg vf : Image) (sk : SecretKey) (h : Hash) :
    let s := initialState (submission Keygen.Image2752.image sg vf) .keygen sk
    ∃ t x z y p q i, Runs .keygen h s y (p+i) (q+(i+147)) 380738 ∧
      p ≤ 29277774 ∧ q ≤ 87099861 ∧ p+i ≤ 29277993 ∧ q+(i+147) ≤ 87100227 ∧
      Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
        (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) t ∧
      Runs .keygen h s z p q 380737 ∧ AfterRefill .keygen h t x z y i := by
  obtain ⟨t,_,_,front,hi,hj,r⟩ := keygen sg vf sk h
  obtain ⟨x,z,y,_,i,_,le,path,out⟩ := r.after_refill64
  have bounds := out.cost
  have prior := LeafAll.join front path
  exact ⟨t,x,z,y,_,_,i,LeafAll.join prior out.run,by omega,by omega,by omega,by omega,r,prior,out⟩

theorem signer_after_refill64 (kg vf : Image) (sk : SecretKey) (msg : Message) (h : Hash) :
    let s := initialState (submission kg Signer.image vf) .sign (sk,msg)
    ∃ t x z y p q i, Runs .sign h s y (p+i) (q+(i+147)) 380738 ∧
      p ≤ 31227766 ∧ q ≤ 89051089 ∧ p+i ≤ 31227985 ∧ q+(i+147) ≤ 89051455 ∧
      First sk h t ∧ Runs .sign h s z p q 380737 ∧ AfterRefill .sign h t x z y i ∧
      Retained.Range h s y 0 389340 (p+i) := by
  obtain ⟨t,_,_,front,hi,hj,r,marks⟩ := loaded_signer_retained sk msg h
  obtain ⟨x,z,y,_,i,_,le,path,out⟩ := Loaded.after_refill64 r
  have bounds := out.cost
  have prior := LeafAll.join front path
  have saved := marks.trans (Retained.skip ⟨_,13,path⟩ marks.bound out.source.marks)
  exact ⟨t,x,z,y,_,_,i,LeafAll.join prior out.run,by omega,by omega,by omega,by omega,r,prior,out,
    saved.trans (Retained.skip ⟨_,1,out.run⟩ saved.bound out.marks)⟩

#print axioms Loaded.after_refill64
#print axioms keygen_after_refill64
#print axioms signer_after_refill64
end Alias29.U2752.HT3.Launch
