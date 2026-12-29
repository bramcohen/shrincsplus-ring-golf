import HT3LaunchRoute2752

/-! From the official loaders through the first comparison at 64
and on to the next seek on 256 or 520. Retain the exact branch cost. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.HT3.Launch.Group (Route route)
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s : MachineState}
  {seed : BitVec 128} {ra sp : Word}

theorem Loaded.route64 (r : Loaded m h seed ra sp s) :
    ∃ v x z y k i j n, Runs m h s y (1267+k+i) (3178+k+j) (13+n) ∧ k ≤ 30 ∧
      Runs m h s z (1267+k) (3178+k) 13 ∧ Route m h s v x z y i j n := by
  obtain ⟨_,_,_,v,k,front,le,_,a,b,_,fifth⟩ := r.fifth_seek
  obtain ⟨x,z,y,i,j,n,out⟩ := route r a b fifth
  have prior : Runs m h s z (1267+k) (3178+k) 13 :=
    LeafAll.price_eq (LeafAll.join front out.prior) (by omega) (by omega) rfl
  exact ⟨v,x,z,y,k,i,j,n,LeafAll.join prior out.run,le,prior,out⟩

theorem keygen_route64 (sk : SecretKey) (h : Hash) :
    let s := initialState images2752 .keygen sk
    ∃ t v x z y p q i j n, Runs .keygen h s y (p+i) (q+j) (380737+n) ∧
      p ≤ 29277774 ∧ q ≤ 87099861 ∧ p+i ≤ 29277914 ∧ q+j ≤ 87100148 ∧
      Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
        (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) t ∧
      Runs .keygen h s z p q 380737 ∧ Route .keygen h t v x z y i j n := by
  obtain ⟨t,_,_,_,v,_,_,_,front,hi,hj,r,a,b,_,fifth⟩ := keygen_fifth_seek sk h
  obtain ⟨x,z,y,i,j,n,out⟩ := route r a b fifth
  obtain ⟨ci,cj,le⟩ := out.cost
  have prior := LeafAll.join front out.prior
  exact ⟨t,v,x,z,y,_,_,i,j,n,LeafAll.join prior out.run,by omega,by omega,by omega,by omega,r,prior,out⟩

theorem signer_route64 (sk : SecretKey) (msg : Message) (h : Hash) :
    let s := initialState legacy2752 .sign (sk,msg)
    ∃ t v x z y p q i j n, Runs .sign h s y (p+i) (q+j) (380737+n) ∧
      p ≤ 31227766 ∧ q ≤ 89051089 ∧ p+i ≤ 31227906 ∧ q+j ≤ 89051376 ∧
      First sk h t ∧ Runs .sign h s z p q 380737 ∧ Route .sign h t v x z y i j n ∧
      Retained.Range h s y 0 389340 (p+i) := by
  obtain ⟨t,_,_,_,v,_,_,_,front,hi,hj,r,a,b,_,fifth,marks⟩ := signer_fifth_seek sk msg h
  obtain ⟨x,z,y,i,j,n,out⟩ := route r a b fifth
  obtain ⟨ci,cj,le⟩ := out.cost
  have prior := LeafAll.join front out.prior
  obtain ⟨_,_,_,_,_,_,d⟩ := out.history
  have saved := marks.trans (Retained.skip ⟨_,7,out.prior⟩ marks.bound d.marks)
  exact ⟨t,v,x,z,y,_,_,i,j,n,LeafAll.join prior out.run,by omega,by omega,by omega,by omega,r,prior,out,
    saved.trans (Retained.skip ⟨j,n,out.run⟩ saved.bound out.marks)⟩

#print axioms Loaded.route64
#print axioms keygen_route64
#print axioms signer_route64
end Alias29.U2752.HT3.Launch
