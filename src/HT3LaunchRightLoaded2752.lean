import HT3LaunchRightStore2752
import HT3LaunchVisits2752

/-! Continue each loader through insertion of the first right record.
The signer additionally retains all 389,340 mark witnesses. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

theorem keygen_right (sg vf : Image) (sk : SecretKey) (h : Hash) :
    let s := initialState (submission Keygen.Image2752.image sg vf) .keygen sk
    ∃ t u i j, Runs .keygen h s t i j 380724 ∧
      Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
        (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) t ∧
      Runs .keygen h t u 86 233 1 ∧ RightEntry .keygen t u (rightAnswer h t) ∧
      Runs .keygen h s u (i+86) (j+233) 380725 ∧ i+86 ≤ 29276563 ∧ j+233 ≤ 87096886 := by
  obtain ⟨t,i,j,r,hi,hj,q⟩ := keygen sg vf sk h
  obtain ⟨u,x,out,_⟩ := q.right_entry
  exact ⟨t,u,i,j,r,q,x,out,LeafAll.join r x,by omega,by omega⟩

theorem loaded_signer_right (sk : SecretKey) (msg : Message) (h : Hash) :
    let s := initialState legacy2752 .sign (sk,msg)
    ∃ t u i j, Runs .sign h s t i j 380724 ∧ First sk h t ∧
      Runs .sign h t u 86 233 1 ∧ RightEntry .sign t u (rightAnswer h t) ∧
      Runs .sign h s u (i+86) (j+233) 380725 ∧ i+86 ≤ 31226555 ∧ j+233 ≤ 89048114 ∧
      Retained.Range h s u 0 389340 (i+86) := by
  obtain ⟨t,i,j,r,hi,hj,q,marks⟩ := loaded_signer_retained sk msg h
  obtain ⟨u,x,out,_⟩ := Loaded.right_entry q
  have keep (p : Word) (hp : Retained.Bank p) : u.getMem p = t.getMem p :=
    out.keep p (.inr (le_trans (by decide) hp.1)) (.inr (le_trans (by decide) hp.1))
  exact ⟨t,u,i,j,r,q,x,out,LeafAll.join r x,by omega,by omega,
    marks.trans (Retained.skip ⟨233,1,x⟩ marks.bound keep)⟩

#print axioms keygen_right
#print axioms loaded_signer_right
end Alias29.U2752.HT3.Launch
