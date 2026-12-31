import HT3LaunchFifth2752

/-! Run from the two image loaders to the seek on frame 516.
Keep the frame 257 source and the same answer function throughout. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s : MachineState}
  {seed : BitVec 128} {ra sp : Word}

theorem Loaded.fifth_seek (r : Loaded m h seed ra sp s) :
    ∃ v t u z k, Runs m h s z (603+k) (1485+k) 6 ∧ k ≤ 30 ∧
      Runs m h s u (456+k) (1191+k) 5 ∧ FourthSeek m h s v k ∧ SecondInsertion m h s v t u ∧
      Runs m h u z 147 294 1 ∧ FifthSeek m h s t u z := by
  obtain ⟨v,t,u,k,front,le,_,a,_,b⟩ := r.second_insert
  obtain ⟨z,path,out⟩ := b.fifth a r
  exact ⟨v,t,u,z,k,LeafAll.price_eq (LeafAll.join front path) (by omega) (by omega) rfl,
    le,front,a,b,path,out⟩

theorem keygen_fifth_seek (sk : SecretKey) (h : Hash) :
    let s := initialState images2752 .keygen sk
    ∃ t v w u z i j k, Runs .keygen h s z i j 380730 ∧ i ≤ 29277110 ∧ j ≤ 87098168 ∧
      Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
        (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) t ∧
      FourthSeek .keygen h t v k ∧ SecondInsertion .keygen h t v w u ∧
      Runs .keygen h u z 147 294 1 ∧ FifthSeek .keygen h t w u z := by
  obtain ⟨t,v,w,u,i,j,k,front,hi,hj,r,a,b⟩ := keygen_second_insert sk h
  obtain ⟨z,path,out⟩ := b.fifth a r
  exact ⟨t,v,w,u,z,_,_,k,LeafAll.join front path,by omega,by omega,r,a,b,path,out⟩

theorem signer_fifth_seek (sk : SecretKey) (msg : Message) (h : Hash) :
    let s := initialState legacy2752 .sign (sk,msg)
    ∃ t v w u z i j k, Runs .sign h s z i j 380730 ∧ i ≤ 31227102 ∧ j ≤ 89049396 ∧
      First sk h t ∧ FourthSeek .sign h t v k ∧ SecondInsertion .sign h t v w u ∧
      Runs .sign h u z 147 294 1 ∧ FifthSeek .sign h t w u z ∧
      Retained.Range h s z 0 389340 i := by
  obtain ⟨t,v,w,u,i,j,k,front,hi,hj,r,a,b,marks⟩ := signer_second_insert sk msg h
  obtain ⟨z,path,out⟩ := b.fifth a r
  exact ⟨t,v,w,u,z,_,_,k,LeafAll.join front path,by omega,by omega,r,a,b,path,out,
    marks.trans (Retained.skip ⟨_,1,path⟩ marks.bound out.marks)⟩

#print axioms Loaded.fifth_seek
#print axioms keygen_fifth_seek
#print axioms signer_fifth_seek
end Alias29.U2752.HT3.Launch
