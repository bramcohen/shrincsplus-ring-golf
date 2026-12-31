import HT3LaunchRefilled2752

/-! The official loaders execute one more HASH after either branch
of the lazy frame 64 comparison. Keep the full signer's mark range. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.HT3.Launch.Group (Continued prepare)
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s : MachineState}
  {seed : BitVec 128} {ra sp : Word}

theorem Loaded.refill64 (r : Loaded m h seed ra sp s) :
    ∃ x z y k i, Runs m h s y (1267+k+i) (3178+k+(i+147)) 14 ∧ k ≤ 30 ∧
      Runs m h s z (1267+k) (3178+k) 13 ∧ Continued m h s x z y i := by
  obtain ⟨x,z,k,front,le,ready⟩ := prepare r
  obtain ⟨y,i,out⟩ := ready.advance r
  exact ⟨x,z,y,k,i,LeafAll.join front out.run,le,front,out⟩

theorem keygen_refill64 (sk : SecretKey) (h : Hash) :
    let s := initialState images2752 .keygen sk
    ∃ t x z y p q i, Runs .keygen h s y (p+i) (q+(i+147)) 380738 ∧
      p ≤ 29277774 ∧ q ≤ 87099861 ∧ p+i ≤ 29277968 ∧ q+(i+147) ≤ 87100202 ∧
      Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
        (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) t ∧
      Runs .keygen h s z p q 380737 ∧ Continued .keygen h t x z y i := by
  obtain ⟨t,_,_,front,hi,hj,r⟩ := keygen Signer.image Verifier.image sk h
  obtain ⟨x,z,y,_,i,_,le,path,out⟩ := r.refill64
  have bounds := out.cost
  have prior := LeafAll.join front path
  exact ⟨t,x,z,y,_,_,i,LeafAll.join prior out.run,by omega,by omega,by omega,by omega,r,prior,out⟩

theorem signer_refill64 (sk : SecretKey) (msg : Message) (h : Hash) :
    let s := initialState legacy2752 .sign (sk,msg)
    ∃ t x z y p q i, Runs .sign h s y (p+i) (q+(i+147)) 380738 ∧
      p ≤ 31227766 ∧ q ≤ 89051089 ∧ p+i ≤ 31227960 ∧ q+(i+147) ≤ 89051430 ∧
      First sk h t ∧ Runs .sign h s z p q 380737 ∧ Continued .sign h t x z y i ∧
      Retained.Range h s y 0 389340 (p+i) := by
  obtain ⟨t,_,_,front,hi,hj,r,marks⟩ := loaded_signer_retained sk msg h
  obtain ⟨x,z,y,_,i,_,le,path,out⟩ := Loaded.refill64 r
  have bounds := out.cost
  have prior := LeafAll.join front path
  have saved := marks.trans (Retained.skip ⟨_,13,path⟩ marks.bound out.source.marks)
  exact ⟨t,x,z,y,_,_,i,LeafAll.join prior out.run,by omega,by omega,by omega,by omega,r,prior,out,
    saved.trans (Retained.skip ⟨_,1,out.run⟩ saved.bound out.marks)⟩

#print axioms Loaded.refill64
#print axioms keygen_refill64
#print axioms signer_refill64
end Alias29.U2752.HT3.Launch
