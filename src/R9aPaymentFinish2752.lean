import SignLogA5Induction2752

/-! Retain the caller and selection through the A5 owner traversal.
See docs/reduction/R9aPaymentSearch2752.md. -/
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

/-- The chosen callback retains the ring entry, protected operands and both bank bounds. -/
def AtSelection (x : Paid) (v t : MachineState) : Prop :=
  ∃ d w y u z a b, Launch x d w ∧ Front x d w y u z a b ∧
    nextReady x d w .ht0 y u ∧
    ∃ right h c, Held a b v right ∧ Roots h c v right ∧ OfferReads x v ∧ ChosenOffer x v t

/-- Evidence at the physical operand of the final callback.
See docs/reduction/R9aPaymentTransitions2752.md. -/
structure SelectedSpan (h : Hash) (s v u : MachineState) (n m i : ℕ) : Prop where
  length : n+m = i
  lower : LowerFrame s v
  counts : countFrame s v
  selected : ∃ b, LogCap.OwnerPass.Ready b v ∧
    Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback.Done b v u
      (h (Alias29.U2752.Signer.Scan.Stores.OwnerOffer.query v)) ∧ u.getReg .x10 = 1

def receiptBudget (h : Hash) (p : Place) (P : MachineState → MachineState → Prop) (s t : MachineState) (L R : ℕ) : Prop :=
  ∃ u w i j, good h ownerStop (.leaf p) s u i ∧ good h ownerStop (.leaf p) t w j ∧
    (((∃ v n m, Prefix image h ownerStop s v n ∧ Prefix image h ownerStop v u m ∧
        SelectedSpan h s v u n m i ∧ P v u) ∧ Typed w ∧ i+84845 ≤ L ∧ j+84845 ≤ R) ∨
      ∃ k l, (RetryCut u .owner k ∧ k = 49) ∧ RetryCut w .owner l ∧
        u.getReg .x2 = 0x18d0 ∧ LowerFrame s u ∧ countFrame s u ∧ Kept s u ∧
        i+(k-45) ≤ L ∧ j+(l-45) ≤ R)

theorem receiptBudget.prepend {P : MachineState → MachineState → Prop} {h : Hash} {p : Place} {s t a b : MachineState}
    {i j L R M N : ℕ} (tail : receiptBudget h p P a b L R)
    (left : good h ownerStop (.leaf p) s a i) (fr : LowerFrame s a) (cf : countFrame s a) (kept : Kept s a)
    (right : good h ownerStop (.leaf p) t b j) (ml : i+L ≤ M) (nr : j+R ≤ N) :
    receiptBudget h p P s t M N := by
  obtain ⟨u,w,m,n,pl,pr,alt⟩ := tail
  refine ⟨u,w,i+m,j+n,goodTrans _ _ _ _ _ _ _ _ left pl,goodTrans h ownerStop (.leaf p) _ _ _ _ _ right pr,?_⟩
  rcases alt with ⟨a,b,c,d⟩ | ⟨k,l,ck,cl,sp,f,g,kp,c,d⟩
  · obtain ⟨v,j,r,path,last,span,sel⟩ := a
    exact .inl ⟨⟨v,i+j,r,left.1.trans path,last,
      ⟨by have := span.length; omega,fr.trans span.lower,
        countTrans _ _ _ cf span.counts,span.selected⟩,sel⟩,b,by omega,by omega⟩
  · exact .inr ⟨k,l,ck,cl,sp,fr.trans f,countTrans _ _ _ cf g,kept.trans kp,by omega,by omega⟩

#print axioms receiptBudget.prepend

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

theorem receiptBudget.weaken {P : MachineState → MachineState → Prop} {h : Hash} {p : Place} {s t : MachineState} {L R M N : ℕ}
    (f : receiptBudget h p P s t L R) (l : L ≤ M) (r : R ≤ N) : receiptBudget h p P s t M N := by
  obtain ⟨u,v,i,j,left,right,alt⟩ := f
  refine ⟨u,v,i,j,left,right,?_⟩
  rcases alt with ⟨x,y,a,b⟩ | ⟨k,m,x,y,sp,fr,cf,kept,a,b⟩
  · exact .inl ⟨x,y,a.trans l,b.trans r⟩
  · exact .inr ⟨k,m,x,y,sp,fr,cf,kept,a.trans l,b.trans r⟩

#print axioms receiptBudget.weaken

variable {x : Paid} {a b d w u z : MachineState} {y : ℕ} {I : OwnerInv}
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

theorem OwnerWalk.prependReceipt {P : MachineState → MachineState → Prop} (f : OwnerWalk h p s t u v n)
    (tail : receiptBudget h p P u v (L + credit u) (R + credit v)) :
    receiptBudget h p P s t (L+n + credit s) (R+n + credit t) := by
  obtain ⟨i,pl,li⟩ := f.physicalRun
  obtain ⟨j,pr,rj⟩ := f.modelRun
  rw [f.left.quiet.cost,f.right.quiet.cost] at tail
  exact tail.prepend pl f.left.region.lower f.left.quiet.tables f.left.kept pr (by omega) (by omega)

#print axioms OwnerWalk.prependReceipt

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

theorem heapZero {P : MachineState → MachineState → Prop} (h : Hash) (p : Place) (left : MissSite l s) (right : MissSite l t)
    (ml : 7 ≤ L) (mr : 7 ≤ R) : receiptBudget h p P s t L R := by
  obtain ⟨u,dry,back,sp,mem⟩ := left.dry h
  obtain ⟨v,path,other,_,_⟩ := right.dry h
  have f : HeapOnly s u := fun q _ => congrFun mem q
  exact ⟨u,v,3,3,⟨dry.1,[],dry.2,by simp⟩,⟨path.1,[],path.2,by simp⟩,
    .inr ⟨49,49,⟨retryOfBack back,rfl⟩,retryOfBack other,sp,f.stable.region.lower,
      f.stable.quiet.tables,f.stable.kept,ml,mr⟩⟩

#print axioms heapZero

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
