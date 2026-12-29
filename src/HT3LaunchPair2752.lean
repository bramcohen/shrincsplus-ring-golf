import HT3LaunchCompare2752
import HT3LaunchVisits2752

/-! Both loader executions reach the first matched HT3 pair.
The original left START and the updated END share a doubleword. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

theorem Loaded.at_match {m : Mode} {h : Hash} {seed : BitVec 128}
    {ra sp : Word} {s : MachineState} (r : Loaded m h seed ra sp s) :
    ∃ w k, Runs m h s w (105+k) (252+k) 1 ∧ k ≤ 14 ∧ FirstPair m s w := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,parent⟩ := r.trace
  exact r.first_partner parent.start

theorem keygen_first_pair (sk : SecretKey) (h : Hash) :
    let s := initialState images2752 .keygen sk
    ∃ t w i j, Runs .keygen h s w i j 380725 ∧ i ≤ 29276596 ∧ j ≤ 87096919 ∧
      Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
        (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) t ∧ FirstPair .keygen t w := by
  obtain ⟨t,i,j,front,hi,hj,loaded⟩ := keygen Signer.image Verifier.image sk h
  obtain ⟨w,k,path,le,pair⟩ := loaded.at_match
  exact ⟨t,w,_,_,LeafAll.join front path,by omega,by omega,loaded,pair⟩

theorem signer_first_pair (sk : SecretKey) (msg : Message) (h : Hash) :
    let s := initialState legacy2752 .sign (sk,msg)
    ∃ t w i j, Runs .sign h s w i j 380725 ∧ i ≤ 31226588 ∧ j ≤ 89048147 ∧
      First sk h t ∧ FirstPair .sign t w ∧ Retained.Range h s w 0 389340 i := by
  obtain ⟨t,i,j,front,hi,hj,loaded,marks⟩ := loaded_signer_retained sk msg h
  obtain ⟨w,k,path,le,pair⟩ := Loaded.at_match loaded
  have keep (p : Word) (hp : Retained.Bank p) : w.getMem p = t.getMem p :=
    pair.keep p (le_trans (by decide) hp.1)
  exact ⟨t,w,_,_,LeafAll.join front path,by omega,by omega,loaded,pair,
    marks.trans (Retained.skip ⟨_,1,path⟩ marks.bound keep)⟩

#print axioms Loaded.at_match
#print axioms keygen_first_pair
#print axioms signer_first_pair
end Alias29.U2752.HT3.Launch
