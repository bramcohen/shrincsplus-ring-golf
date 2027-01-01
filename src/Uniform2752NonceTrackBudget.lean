import Uniform2752NoncePublicWalk

/-! NonceTrackedBoundary2752. -/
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

open Cache (Slot Hot)
open Reserve (rank suffix)

inductive TrackCut (D : MenuRelation) (x : Paid) {h : Height} (C : Finset (Slot h))
    (s t : MachineState) : ℕ → Prop where
  | seek {A c : ℕ → ℕ} {j : ℕ} (node : SeekingFor D x A c C s t j) :
      TrackCut D x C s t (rank A c C s j)
  | fresh {A c : ℕ → ℕ} {j n : ℕ} (row : NewRowFor D x A c C s t j n) :
      TrackCut D x C s t (rank A c C s j + suffix n 0)

def TrackBudget {h : Height} (C : Finset (Slot h)) (x : Paid) (g : Hash) (a b s t : MachineState) (L R : ℕ) : Prop :=
  ∃ u v i j, good x.h ownerStop (.leaf x.p) s u i ∧ good g ownerStop (.leaf x.p) t v j ∧
    ((Back x.caller u 0 ∧ Back x.caller v 0 ∧ i+4 ≤ L ∧ j+4 ≤ R) ∨
     (SuccessAt x a b u v ∧ Back x.caller u 1 ∧ Back x.caller v 1 ∧
        i+84845 ≤ L ∧ j+84845 ≤ R ∧ (∀ w ∈ C, Hot u w) ∧
        GoodAt x.p g (Hot (d := h) u) t v j))

variable {x : Paid} {g : Hash} {h : Height} {a b s t u v : MachineState}
  {L R M N i j B : ℕ} {D : MenuRelation} {C E : Finset (Slot h)}

theorem TrackBudget.weaken (f : TrackBudget C x g a b s t L R) (l : L ≤ M) (r : R ≤ N) :
    TrackBudget C x g a b s t M N := by
  obtain ⟨u,v,i,j,left,right,alt⟩ := f
  refine ⟨u,v,i,j,left,right,?_⟩
  rcases alt with ⟨m,n,a₁,a₂⟩ | ⟨hit,m,n,a₁,a₂,more⟩
  · exact .inl ⟨m,n,a₁.trans l,a₂.trans r⟩
  · exact .inr ⟨hit,m,n,a₁.trans l,a₂.trans r,more⟩

theorem TrackBudget.pushBound {i m k L M : Nat} (l : i+L ≤ M) (a : m+k ≤ L) : i+m+k ≤ M :=
  Nat.le_trans (Nat.le_of_eq (Nat.add_assoc i m k)) (Nat.le_trans (Nat.add_le_add_left a i) l)

theorem TrackBudget.prepend (tail : TrackBudget E x g a b u v L R)
    (left : good x.h ownerStop (.leaf x.p) s u i) (right : GoodAt x.p g (fun z : Slot h => z ∈ E) t v j)
    (sub : C ⊆ E)
    (l : i+L ≤ M) (r : j+R ≤ N) : TrackBudget C x g a b s t M N := by
  obtain ⟨w,z,m,n,p,q,alt⟩ := tail
  refine ⟨w,z,i+m,j+n,goodTrans _ _ _ _ _ _ _ _ left p,goodTrans _ _ _ _ _ _ _ _ right.forget q,?_⟩
  rcases alt with ⟨one,two,a₁,a₂⟩ | ⟨hit,one,two,a₁,a₂,hot,path⟩
  · exact .inl ⟨one,two,TrackBudget.pushBound l a₁,TrackBudget.pushBound r a₂⟩
  · exact .inr ⟨hit,one,two,TrackBudget.pushBound l a₁,TrackBudget.pushBound r a₂,fun z hz => hot z (sub hz),
      (right.mono hot).trans path⟩

def TrackWithin {h : Height} (C : Finset (Slot h)) (x : Paid) (g : Hash) (a b s t : MachineState) (B : ℕ) :=
  TrackBudget C x g a b s t (B+40*slots s+credit s) (B+40*slots s+credit t)

def TrackSmaller (D : MenuRelation) (x : Paid) (g : Hash) (h : Height) (a b : MachineState) (B : ℕ) :=
  ∀ {s t M} {C : Finset (Slot h)}, M < B → Held a b s t → TrackCut D x C s t M → TrackWithin C x g a b s t M

theorem TrackWithin.mono (tail : TrackWithin C x g a b s t M) (le : M ≤ B) :
    TrackWithin C x g a b s t B := by
  unfold TrackWithin at *
  have inc := Nat.add_le_add_right le (40*slots s)
  exact tail.weaken (Nat.add_le_add_right inc _) (Nat.add_le_add_right inc _)

theorem TrackBudget.quietBound {i n m B c : Nat} (run : i ≤ n) (room : m+n ≤ B) :
    i+(m+c) ≤ B+c := by
  rw [← Nat.add_assoc,Nat.add_comm i m]
  exact Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_left run m) room) c

theorem TrackWithin.prepend (tail : TrackWithin C x g a b u v M)
    (walk : PublicWalk x.h g x.p s t u v N) (bound : M+N ≤ B) : TrackWithin C x g a b s t B := by
  obtain ⟨i,l,li⟩ := walk.physicalRun
  obtain ⟨j,r,rj⟩ := walk.publicRun
  have same : slots u = slots s := congrArg BitVec.toNat walk.left.quiet.number
  unfold TrackWithin at *
  rw [walk.left.quiet.cost,walk.right.quiet.cost,same] at tail
  have room : M+40*slots s+N ≤ B+40*slots s := by
    rw [Nat.add_right_comm M]
    exact Nat.add_le_add_right bound _
  exact tail.prepend l (r (fun z : Slot h => z ∈ C)) (fun _ hx => hx)
    (TrackBudget.quietBound li room) (TrackBudget.quietBound rj room)

theorem TrackSmaller.walk (ih : TrackSmaller D x g h a b B) (held : Held a b s t)
    (go : PublicWalk x.h g x.p s t u v N) (next : TrackCut D x C u v M)
    (cost : M+N ≤ B) (pos : 0 < N) : TrackWithin C x g a b s t B :=
  (ih (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) cost) (go.held held) next).prepend go cost

#print axioms TrackBudget.weaken
#print axioms TrackBudget.pushBound
#print axioms TrackBudget.prepend
#print axioms TrackBudget.quietBound
#print axioms TrackWithin.mono
#print axioms TrackWithin.prepend
#print axioms TrackSmaller.walk
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
