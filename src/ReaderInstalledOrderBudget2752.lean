import ReaderInstalledOrderTrace2752
import R9aPaymentSelect2752

/-! See ReaderInstalledProducer2752 §50. -/
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.U2752.LogCap (HasCounts)
open Uniform2752.Digest (Place)
open Issue (Prefix ownerStop haltRun)
open Issue.Opening (Typed)
open Alias29.U2752.Retained (Kept)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

def orderBudget (h : Hash) (p : Place) (tree : Tree) (P : MachineState → MachineState → Prop) (s t : MachineState) (L R : ℕ) : Prop :=
  ∃ u w i j, good h ownerStop (.leaf p) s u i ∧ good h ownerStop (.leaf p) t w j ∧
    (((∃ v n m, Prefix image h ownerStop s v n ∧ Prefix image h ownerStop v u m ∧
        n+m = i ∧ P v u) ∧ (Typed w ∧ OrderTrace h p tree t j) ∧ i+84845 ≤ L ∧ j+84845 ≤ R) ∨
      ∃ k l, (RetryCut u .owner k ∧ k = 49) ∧ RetryCut w .owner l ∧
        u.getReg .x2 = 0x18d0 ∧ LowerFrame s u ∧ countFrame s u ∧ Kept s u ∧
        i+(k-45) ≤ L ∧ j+(l-45) ≤ R)

theorem orderBudget.prepend {tree : Tree} {P : MachineState → MachineState → Prop} {h : Hash} {p : Place} {s t a b : MachineState}
    {i j L R M N : ℕ} (tail : orderBudget h p tree P a b L R)
    (left : good h ownerStop (.leaf p) s a i) (fr : LowerFrame s a) (cf : countFrame s a) (kept : Kept s a)
    (right : good h ownerStop (.leaf p) t b j)
    (extendOrder : ∀ n, OrderTrace h p tree b n → OrderTrace h p tree t (j+n))
    (ml : i+L ≤ M) (nr : j+R ≤ N) :
    orderBudget h p tree P s t M N := by
  obtain ⟨u,w,m,n,pl,pr,alt⟩ := tail
  refine ⟨u,w,i+m,j+n,goodTrans _ _ _ _ _ _ _ _ left pl,goodTrans h ownerStop (.leaf p) _ _ _ _ _ right pr,?_⟩
  rcases alt with ⟨a,b,c,d⟩ | ⟨k,l,ck,cl,sp,f,g,kp,c,d⟩
  · obtain ⟨v,j,r,path,last,eq,sel⟩ := a
    exact .inl ⟨⟨v,i+j,r,left.1.trans path,last,by omega,sel⟩,⟨b.1,extendOrder _ b.2⟩,by omega,by omega⟩
  · exact .inr ⟨k,l,ck,cl,sp,fr.trans f,countTrans _ _ _ cf g,kept.trans kp,by omega,by omega⟩

#print axioms orderBudget.prepend

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Stores.OwnerOffer (query count)
open Stores.OwnerOffer.Callback (Done Resume)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

theorem orderBudget.weaken {tree : Tree} {P : MachineState → MachineState → Prop} {h : Hash} {p : Place} {s t : MachineState} {L R M N : ℕ}
    (f : orderBudget h p tree P s t L R) (l : L ≤ M) (r : R ≤ N) : orderBudget h p tree P s t M N := by
  obtain ⟨u,v,i,j,left,right,alt⟩ := f
  refine ⟨u,v,i,j,left,right,?_⟩
  rcases alt with ⟨x,y,a,b⟩ | ⟨k,m,x,y,sp,fr,cf,kept,a,b⟩
  · exact .inl ⟨x,y,a.trans l,b.trans r⟩
  · exact .inr ⟨k,m,x,y,sp,fr,cf,kept,a.trans l,b.trans r⟩

#print axioms orderBudget.weaken

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Alias29.U2752.LogCap.OwnerPass (ownerRegion regionFrame credit)
open Alias29.U2752.Retained (Kept)
open Issue (ownerStop Prefix)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000
variable {s t u v a b : MachineState} {h : Hash} {p : Place} {n m L R : ℕ}

theorem OwnerWalk.prependOrder {tree : Tree} {P : MachineState → MachineState → Prop} (f : OwnerWalk h p s t u v n)
    (tail : orderBudget h p tree P u v (L + credit u) (R + credit v)) :
    orderBudget h p tree P s t (L+n + credit s) (R+n + credit t) := by
  obtain ⟨i,pl,li⟩ := f.physicalRun
  obtain ⟨j,pr,rj⟩ := f.modelRun
  rw [f.left.quiet.cost,f.right.quiet.cost] at tail
  exact tail.prepend pl f.left.region.lower f.left.quiet.tables f.left.kept pr
    (fun _ seq => seq.before pr f.right) (by omega) (by omega)

#print axioms OwnerWalk.prependOrder

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Alias29.U2752.LogCap.OwnerPass (suffix suffix_old suffix_new retryOfBack)
open Stores.OwnerOffer (Tree miss_return)
open Stores.OwnerOffer.Callback (Back)
open Attached.Route (height)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
variable {l : Tree} {s t : MachineState} {L R : ℕ}

theorem heapOrderZero {tree : Tree} {P : MachineState → MachineState → Prop} (h : Hash) (p : Place) (left : MissSite l s) (right : MissSite l t)
    (ml : 7 ≤ L) (mr : 7 ≤ R) : orderBudget h p tree P s t L R := by
  obtain ⟨u,dry,back,sp,mem⟩ := left.dry h
  obtain ⟨v,path,other,_,_⟩ := right.dry h
  have f : HeapOnly s u := fun q _ => congrFun mem q
  exact ⟨u,v,3,3,⟨dry.1,[],dry.2,by simp⟩,⟨path.1,[],path.2,by simp⟩,
    .inr ⟨49,49,⟨retryOfBack back,rfl⟩,retryOfBack other,sp,f.stable.region.lower,
      f.stable.quiet.tables,f.stable.kept,ml,mr⟩⟩

#print axioms heapOrderZero

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

namespace Alias29.U2752.LogCap.OwnerPass
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.OwnerOffer (Tree query count)
open Stores.OwnerOffer.Callback (Done Resume)
open SignerLog.Scan.TargetStages.Retry.A5 (orderBudget OfferAt OrderTrace)
open SignerLog.Scan.TargetStages.Issue.Opening (Typed)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

theorem OfferAgreement.stepOrder {P : MachineState → MachineState → Prop} {l : Tree} {s u : MachineState} {h : Hash} {p : Place} {L R : ℕ}
    (agree : OfferAgreement s u) (left : Ready l s) (right : Ready l u)
    (loc : OfferAt p s) (otherLoc : OfferAt p u) (small : pad s < 14)
    (ml : 84845 ≤ L) (mr : 84845 ≤ R)
    (select : ∀ t v, Done l s t (h (query s)) → Done l u v (h (query u)) →
      t.getReg .x10 = 1 → v.getReg .x10 = 1 → P s t ∧ Typed v)
    (again : ∀ t v, Done l s t (h (query s)) → Done l u v (h (query u)) →
      Resume l s t → Resume l u v → slots t + 1 = slots s → pad t < 14 →
      count v = count t → v.getMem 0x18f8 = t.getMem 0x18f8 →
      orderBudget h p l P t v (L + credit t) (R + credit v)) :
    orderBudget h p l P s u (L + credit s) (R + credit u) := by
  have small' : pad u < 14 := by unfold pad; rw [agree.pad]; exact small
  have ls := left.reserve small
  have rs := right.reserve small'
  obtain ⟨t,i,path,li,cheap,fr,sp,first⟩ := left.goodTotal loc h
  obtain ⟨v,j,other,rj,cheap',_,_,second⟩ := right.goodTotal otherLoc h
  have kept : Retained.Kept s t :=
    .of_frame (fun q hq => fr.high q ((by decide : 0x800000 ≤ 0x830000).trans hq.1))
  rcases agree.paired first second with ⟨cut,cut'⟩ | ⟨done,done',hit | resume⟩
  · exact ⟨t,v,i,j,path,other,.inr ⟨49,49,⟨cut,rfl⟩,cut',sp,fr.lower,fr.counts,kept,
      by omega,by omega⟩⟩
  · obtain ⟨a,b⟩ := select t v done done' hit.1 hit.2
    exact ⟨t,v,i,j,path,other,.inl ⟨⟨s,0,i,SignerLog.Scan.TargetStages.Issue.Prefix.refl,path.1,by omega,a⟩,
      ⟨b,OrderTrace.selected otherLoc right.more other rj done' hit.2 b⟩,by omega,by omega⟩⟩
  · obtain ⟨back,back',zero⟩ := resume
    obtain ⟨cost,dec,lim⟩ := creditResume left done zero small li cheap
    have cost' := (creditResume right done' ((agree.statusEq h).trans zero) small' rj cheap').1
    obtain ⟨number,pads⟩ := agree.after done done'
    have tail := again t v done done' back back' dec lim number pads
    exact tail.prepend path fr.lower fr.counts kept other
      (fun _ seq => seq.resume otherLoc right.more other rj done' back') (by omega) (by omega)

#print axioms OfferAgreement.stepOrder

end Alias29.U2752.LogCap.OwnerPass
