import HT3LaunchGroupDecision2752

/-! Extend both actual loaders through the first comparison at
frame 64. The extra seven HASH blocks use the original answer function. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.HT3.Launch.Group (Decision64 decide64)
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s : MachineState}
  {seed : BitVec 128} {ra sp : Word}

theorem Loaded.compare64 (r : Loaded m h seed ra sp s) :
    ∃ t u v x z k, Runs m h s z (1267+k) (3178+k) 13 ∧ k ≤ 30 ∧
      Runs m h s v (603+k) (1485+k) 6 ∧ Runs m h v z 664 1693 7 ∧
      Decision64 m h s t u v x z := by
  obtain ⟨_,t,u,v,k,front,le,_,_,_,_,fifth⟩ := r.fifth_seek
  obtain ⟨x,z,path,out⟩ := decide64 fifth r
  exact ⟨t,u,v,x,z,k,LeafAll.price_eq (LeafAll.join front path) (by omega) (by omega) rfl,
    le,front,path,out⟩

theorem keygen_compare64 (sk : SecretKey) (h : Hash) :
    let s := initialState images2752 .keygen sk
    ∃ t w u v x z i j, Runs .keygen h s z i j 380737 ∧ i ≤ 29277774 ∧ j ≤ 87099861 ∧
      Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
        (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) t ∧
      Runs .keygen h s v (i-664) (j-1693) 380730 ∧
      Runs .keygen h v z 664 1693 7 ∧ Decision64 .keygen h t w u v x z := by
  obtain ⟨t,_,w,u,v,i,j,_,front,hi,hj,r,_,_,_,fifth⟩ := keygen_fifth_seek sk h
  obtain ⟨x,z,path,out⟩ := decide64 fifth r
  exact ⟨t,w,u,v,x,z,_,_,LeafAll.join front path,by omega,by omega,r,by simpa only [Nat.add_sub_cancel] using front,path,out⟩

theorem signer_compare64 (sk : SecretKey) (msg : Message) (h : Hash) :
    let s := initialState legacy2752 .sign (sk,msg)
    ∃ t w u v x z i j, Runs .sign h s z i j 380737 ∧ i ≤ 31227766 ∧ j ≤ 89051089 ∧
      First sk h t ∧ Runs .sign h s v (i-664) (j-1693) 380730 ∧
      Runs .sign h v z 664 1693 7 ∧ Decision64 .sign h t w u v x z ∧
      Retained.Range h s z 0 389340 i := by
  obtain ⟨t,_,w,u,v,i,j,_,front,hi,hj,r,_,_,_,fifth,marks⟩ := signer_fifth_seek sk msg h
  obtain ⟨x,z,path,out⟩ := decide64 fifth r
  exact ⟨t,w,u,v,x,z,_,_,LeafAll.join front path,by omega,by omega,r,by simpa only [Nat.add_sub_cancel] using front,path,out,
    marks.trans (Retained.skip ⟨_,7,path⟩ marks.bound out.marks)⟩

#print axioms Loaded.compare64
#print axioms keygen_compare64
#print axioms signer_compare64
end Alias29.U2752.HT3.Launch
