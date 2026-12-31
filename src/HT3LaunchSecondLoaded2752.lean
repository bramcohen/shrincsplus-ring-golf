import HT3LaunchSecondInsert2752

/-! Run the fourth tip and the frame 257 insertion from both image loaders. -/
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

theorem Loaded.second_insert (r : Loaded m h seed ra sp s) :
    ∃ v w u k, Runs m h s u (456+k) (1191+k) 5 ∧ k ≤ 30 ∧
      Runs m h s v (312+k) (753+k) 3 ∧ FourthSeek m h s v k ∧
      Runs m h v u 144 438 2 ∧ SecondInsertion m h s v w u := by
  obtain ⟨v,k,front,le,a⟩ := r.fourth_seek
  obtain ⟨w,u,path,b⟩ := a.second_insert r
  exact ⟨v,w,u,k,LeafAll.price_eq (LeafAll.join front path) (by omega) (by omega) rfl,
    le,front,a,path,b⟩

theorem keygen_second_insert (sk : SecretKey) (h : Hash) :
    let s := initialState images2752 .keygen sk
    ∃ t v w u i j k, Runs .keygen h s u i j 380729 ∧ i ≤ 29276963 ∧ j ≤ 87097874 ∧
      Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
        (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) t ∧
      FourthSeek .keygen h t v k ∧ SecondInsertion .keygen h t v w u := by
  obtain ⟨t,v,i,j,k,front,hi,hj,r,a⟩ := keygen_fourth_seek sk h
  obtain ⟨w,u,path,b⟩ := a.second_insert r
  exact ⟨t,v,w,u,_,_,k,LeafAll.join front path,by omega,by omega,r,a,b⟩

theorem signer_second_insert (sk : SecretKey) (msg : Message) (h : Hash) :
    let s := initialState legacy2752 .sign (sk,msg)
    ∃ t v w u i j k, Runs .sign h s u i j 380729 ∧ i ≤ 31226955 ∧ j ≤ 89049102 ∧
      First sk h t ∧ FourthSeek .sign h t v k ∧ SecondInsertion .sign h t v w u ∧
      Retained.Range h s u 0 389340 i := by
  obtain ⟨t,v,i,j,k,front,hi,hj,r,a,marks⟩ := signer_fourth_seek sk msg h
  obtain ⟨w,u,path,b⟩ := a.second_insert r
  exact ⟨t,v,w,u,_,_,k,LeafAll.join front path,by omega,by omega,r,a,b,
    marks.trans (Retained.skip ⟨_,2,path⟩ marks.bound b.marks)⟩

#print axioms Loaded.second_insert
#print axioms keygen_second_insert
#print axioms signer_second_insert
end Alias29.U2752.HT3.Launch
