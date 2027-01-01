import SignLogA5History2752
import SignLogA5Packed2752

/-! Both physical outcomes and permission on the isolated path.
See SignLogA5OwnerCuts2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.LogCap (HasCounts)
open Uniform2752.Digest (Place)
open Issue (Prefix ownerStop haltRun)
open Issue.Opening (Typed log_not_issued)
open Alias29.U2752.Retained (Kept)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def pairedCounted (h : Hash) (p : Place) (s t : MachineState) (b : ℕ) : Prop :=
  ∃ u w i j, Prefix image h ownerStop s u i ∧ good h ownerStop (.leaf p) t w j ∧
    ((Typed u ∧ Typed w ∧ i+84845 ≤ b ∧ j+84845 ≤ CYCLE_LIMIT) ∨
      ∃ k l, RetryCut u .owner k ∧ RetryCut w .owner l ∧
        u.getReg .x2 = 0x18d0 ∧ LowerFrame s u ∧ countFrame s u ∧ Kept s u ∧
        i+(k-45) ≤ b ∧ j+(l-45) ≤ CYCLE_LIMIT)

theorem ownerBodyFromPair {tree : MachineState} {h : Hash} {u s v : MachineState}
    {p : Place} {r : Salt} {a : BitVec 256} {y : ℕ}
    (pre : Prefix image h ownerStop u s 359) (fr : LowerFrame u s)
    (ok : HasCounts s) (bank : BankFrom tree s)
    (pair : pairedCounted h p s (ownerStart v r a p y) 700000000) :
    finished h ownerStop (.leaf p) (ownerStart v r a p y) ∧
    ((evalWithAnswerFn h (owner v r a p y)).2 = some () →
      Succeeds image h u (700000359+1)) ∧
    ((evalWithAnswerFn h (owner v r a p y)).2 = none →
      Miss u (haltRun h u).1 .owner (haltRun h u).2.steps 700000359 ∧
      HasCounts (haltRun h u).1 ∧ BankFrom tree (haltRun h u).1) := by
  have small : 700000359 ≤ CYCLE_LIMIT := by decide
  obtain ⟨x,w,i,j,left,right,alt⟩ := pair
  rcases alt with ⟨tx,tw,cost,room⟩ | ⟨k,l,cx,cw,stack,frame,cf,kept,cost,room⟩
  · obtain ⟨z,n,pz,tz,dz,issuedZ,nz⟩ := packed h w tw
    have rightPath := goodTrans h ownerStop (.leaf p) _ _ _ _ _ right ⟨pz,[],tz,by simp⟩
    have roomZ : j+n ≤ CYCLE_LIMIT := by omega
    refine ⟨⟨z,j+n,rightPath,dz,roomZ⟩,?_,?_⟩
    · intro _
      obtain ⟨m,b,pm,_,dm,issuedM,bm⟩ := packed h x tx
      have fit : 359+(i+b) ≤ 700000359 := by omega
      obtain ⟨state,steps⟩ := Issue.owner_result (pre.trans (left.trans pm)) dm (fit.trans small)
      apply (Issue.halt_link h u).success (b := 1)
      · rw [state]
        exact Issue.succeeds issuedM
      · rw [steps]
        omega
    · intro no
      have model := (Issue.owner_result rightPath.1 dz roomZ).1
      unfold owner at no
      rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure] at no
      change (if issued (haltRun h (ownerStart v r a p y)).1 then some () else none) =
        none at no
      simp only [model,issuedZ,if_true] at no
      contradiction
  · obtain ⟨z,pz,tz,pcz,_,_,_⟩ := ownerCut h w l cw
    have rightPath := goodTrans h ownerStop (.leaf p) _ _ _ _ _ right ⟨pz,[],tz,by simp⟩
    have done : Issue.Endpoint image ownerStop z := .inl (.inl pcz)
    refine ⟨⟨z,_,rightPath,done,room⟩,?_,?_⟩
    · intro yes
      have hit := Issue.owner_issue (h := h) (v := v) (r := r) (a := a) (p := p)
        (target := y) yes
      rw [(Issue.owner_result rightPath.1 done room).1,log_not_issued z pcz] at hit
      contradiction
    · intro _
      obtain ⟨m,pm,_,pcm,base,saved,cfm,km⟩ := ownerCutKept h x k cx
      have fit : 359+(i+(k-45)) ≤ 700000359 := by omega
      obtain ⟨state,steps⟩ := Issue.owner_result (pre.trans (left.trans pm))
        (.inl (.inl pcm)) (fit.trans small)
      rw [state,steps]
      exact ⟨⟨pcm,base.trans stack,fr.trans (frame.trans saved),fit⟩,
        counts s m ok (countTrans s x m cf cfm),bank.move (kept.trans km)⟩

#print axioms ownerBodyFromPair
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
