import Uniform2752JoinVisit

/-! Criteria for the fresh and replay caps of a visit price. All
premises refer to the real retry log and physical search states. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer (Tree)
open Uniform2752.JoinReuse (Pair)
open Uniform2752.Digest (Place)
open TopBatch (w read)
open JoinSweep (Plan Travel ModeZero AllSaved Covered RootData Offers AtSeek Issued cost)
open LowerFrames (seekPC base)
open RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

variable {s t u : MachineState} {l : Layer} {plan r : Plan} {out : List Pair}
  {q : Hash} {T : Tree} {f : Tree.Prepare} {n : Nat}
open JoinSweep (cursorAt stepAt prior)

open JoinSweep (CleanHeap LeafInputs producerLimit)
variable {A : Word → Prop} {old decoded : MachineState} {p : Place}
  {b leafPrice : Nat}


variable {a : BitVec 256} {R : Recipe} {j : Nat}

def NoRecovery (clean : CleanHeap l q T f) (p : Place) :=
  ∀ v start, VisitInput p l v → LeafInputs l q v T f → LowerFrames.Ready l v start →
    ∀ r t k, Handoff l q T f clean.plan r start t k (slots start) → 0 < slots t →
    ∀ plan s xs i m, Meter l q T f clean.plan start plan s xs i →
      Travel l q T f 1 plan r s t m → k = i+m → xs = prior r l (stepAt t 1) → False

def WithinDemand (clean : CleanHeap l q T f) (p : Place) (j : Nat) (D : Nat → Nat) :=
  ∀ v start, VisitInput p l v → LeafInputs l q v T f → LowerFrames.Ready l v start →
    ∀ t k, LastOffer l q T f clean.plan start t k p →
    ∀ plan s xs i r u x m, Meter l q T f clean.plan start plan s xs i →
      Travel l q T f 1 plan r s u m → JoinLoaded r l q u T f (xs ++ [x]) →
      u.pc = (parent l).base → Run q u t 1 → xs.length + 1 ≤ slots start →
      xs.length + 1 ≤ j ∧ work l u ≤ D (xs.length + 1)

theorem Billed.demand {clean : CleanHeap l q T f} {D : Nat → Nat}
    (bill : Billed clean p s n) (input : VisitInput p l s) (data : LeafInputs l q s T f)
    (firstPass : NoRecovery clean p) (cost : WithinDemand clean p j D) (mono : Monotone D) :
    n ≤ j + D j := by
  obtain ⟨start,ready,⟨t,last⟩ | ⟨_,r,t,k,back,live,plan,v,xs,i,m,prev,path,eq,hist⟩⟩ := bill
  · obtain ⟨plan,v,xs,i,r,u,x,m,prev,path,loaded,pc,used,price,lim⟩ := last.bill
    obtain ⟨le,bound⟩ := cost s start input data ready t n last plan v xs i r u x m
      prev path loaded pc used lim
    rw [price]
    exact Nat.add_le_add le (bound.trans (mono le))
  · exact False.elim (firstPass s start input data ready r t k back live plan v xs i m prev path eq hist)

theorem visitPrice_demand {D : Nat → Nat}
    (clean : CleanHeap l q (R q p a l).1 (R q p a l).2)
    (firstPass : NoRecovery clean p) (cost : WithinDemand clean p j D) (mono : Monotone D) :
    visitPrice R leafPrice l q p a ≤ leafPrice + j + D j := by
  rw [visitPrice,Nat.add_assoc]
  apply Nat.add_le_add_left
  apply visitFee_le_iff.mpr
  rintro fee (⟨_,v,input,data,bill⟩ | ⟨bad,_⟩)
  · exact bill.demand input data firstPass cost mono
  · exact False.elim (bad clean)

#print axioms visitPrice_demand
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
