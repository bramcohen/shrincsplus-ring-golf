import SignLogA5Capacity2752

/-! Both paths retain permission and the same exit bit. See NonceAcrossBudget2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.OwnerOffer.Callback (Back)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Issue (ownerStop)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

def AcrossBudget (x : Paid) (g : Hash) (a b s t : MachineState) (L R : ℕ) : Prop :=
  ∃ u v i j, good x.h ownerStop (.leaf x.p) s u i ∧ good g ownerStop (.leaf x.p) t v j ∧
    ((Back x.caller u 0 ∧ Back x.caller v 0 ∧ i+4 ≤ L ∧ j+4 ≤ R) ∨
     (SuccessAt x a b u v ∧ Back x.caller u 1 ∧ Back x.caller v 1 ∧
        i+84845 ≤ L ∧ j+84845 ≤ R))

variable {x : Paid} {g : Hash} {h : Height} {a b s t u v : MachineState}
  {L R M N i j B : ℕ} {D : MenuRelation}

theorem AcrossBudget.weaken (f : AcrossBudget x g a b s t L R) (l : L ≤ M) (r : R ≤ N) :
    AcrossBudget x g a b s t M N := by
  obtain ⟨u,v,i,j,left,right,alt⟩ := f
  refine ⟨u,v,i,j,left,right,?_⟩
  rcases alt with ⟨m,n,_,_⟩ | ⟨hit,m,n,_,_⟩
  · exact .inl ⟨m,n,by omega,by omega⟩
  · exact .inr ⟨hit,m,n,by omega,by omega⟩

theorem AcrossBudget.prepend (tail : AcrossBudget x g a b u v L R)
    (left : good x.h ownerStop (.leaf x.p) s u i) (right : good g ownerStop (.leaf x.p) t v j)
    (l : i+L ≤ M) (r : j+R ≤ N) : AcrossBudget x g a b s t M N := by
  obtain ⟨w,z,m,n,p,q,alt⟩ := tail
  refine ⟨w,z,i+m,j+n,goodTrans _ _ _ _ _ _ _ _ left p,goodTrans _ _ _ _ _ _ _ _ right q,?_⟩
  rcases alt with ⟨one,two,_,_⟩ | ⟨hit,one,two,_,_⟩
  · exact .inl ⟨one,two,by omega,by omega⟩
  · exact .inr ⟨hit,one,two,by omega,by omega⟩

def AcrossWithin (x : Paid) (g : Hash) (a b s t : MachineState) (B : ℕ) :=
  AcrossBudget x g a b s t (B+40*slots s+credit s) (B+40*slots s+credit t)

def AcrossSmaller (D : MenuRelation) (x : Paid) (g : Hash) (h : Height) (a b : MachineState) (B : ℕ) :=
  ∀ {s t M}, M < B → Held a b s t → BoundaryFor D x h s t M → AcrossWithin x g a b s t M

theorem AcrossWithin.mono (tail : AcrossWithin x g a b s t M) (le : M ≤ B) :
    AcrossWithin x g a b s t B := by
  unfold AcrossWithin at *
  exact tail.weaken (by omega) (by omega)

theorem AcrossWithin.prepend (tail : AcrossWithin x g a b u v M)
    (walk : OwnerWalkFor x.h g x.p s t u v N) (bound : M+N ≤ B) : AcrossWithin x g a b s t B := by
  obtain ⟨i,l,li⟩ := walk.physicalRun
  obtain ⟨j,r,rj⟩ := walk.modelRun
  have same : slots u = slots s := congrArg BitVec.toNat walk.left.quiet.number
  unfold AcrossWithin at *
  rw [walk.left.quiet.cost,walk.right.quiet.cost] at tail
  exact tail.prepend l r (by omega) (by omega)

theorem AcrossSmaller.walk (ih : AcrossSmaller D x g h a b B) (held : Held a b s t)
    (go : OwnerWalkFor x.h g x.p s t u v N) (next : BoundaryFor D x h u v M)
    (cost : M+N ≤ B) (pos : 0 < N) : AcrossWithin x g a b s t B :=
  (ih (by omega : M < B) (go.held held) next).prepend go cost

#print axioms AcrossBudget.weaken
#print axioms AcrossBudget.prepend
#print axioms AcrossWithin.mono
#print axioms AcrossWithin.prepend
#print axioms AcrossSmaller.walk
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
