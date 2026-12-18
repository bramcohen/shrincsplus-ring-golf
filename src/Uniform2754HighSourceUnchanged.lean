import Uniform2754HighSourceSign
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
open Contacts Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2800000
variable (k : Fin 3) (x : Ticket) (i : ℕ) {n : ℕ}

def clean (a y : Ticket) := a=y ∨ ∃ (t : Fin 46) (j : ℕ) (z : ℤ),
  t.val=i+1+j ∧ j≤1 ∧ 0≤z ∧ z≤2 ∧
  (siblingFrame (Event.path k x) i).atSite j ((Event.path k a).site (i+1+j)) (1024+z) ∧
  known t (t.val/4) y a

theorem cleanSite {a y : Ticket} (m : clean k x i a y) (d : ℕ) (le : d ≤ i) :
    (Event.path k y).site (d+1)=(Event.path k a).site (d+1) := by
  rcases m with rfl|⟨t,j,z,l,_,_,_,_,q⟩
  · rfl
  exact knownSite k q _ (by omega)

theorem cleanSend {a y : Ticket} (m : clean k x i a y) (d : ℕ) (le : d ≤ i) :
    (Sibling (Event.path k y) d=Sibling (Event.path k x) d ∧ Event.digits x d≤Event.digits y d) ↔
    (Sibling (Event.path k a) d=Sibling (Event.path k x) d ∧ Event.digits x d≤Event.digits a d) := by
  rcases m with rfl|⟨_,_,_,t,u,v,w,p,q⟩
  · rfl
  exact signFree k x t u v w p q le

theorem cleanFirst (a b : Bucket n) (m : ∀ u, clean k x i (a u) (b u)) :
    First (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) i ↔
    First (Event.tapes k a) (Event.path k x) (Event.digits ∘ a) (Event.digits x) i := by
  have D (d : ℕ) (h : d ≤ i) :
      Direct (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) d ↔
      Direct (Event.tapes k a) (Event.path k x) (Event.digits ∘ a) (Event.digits x) d := by
    apply or_congr
    · apply exists_congr
      intro u
      exact iff_of_eq (congrArg (fun s => s=Sibling (Event.path k x) d) (cleanSite k x i (m u) d h))
    exact exists_congr (fun u => cleanSend k x i (m u) d h)
  have I (d : ℕ) (h : d ≤ i) :
      Immediate (Event.tapes k b) (Event.path k x) d ↔
      Immediate (Event.tapes k a) (Event.path k x) d :=
    forall_congr' (fun c => exists_congr (fun u =>
      iff_of_eq (congrArg (fun s => Pair s (step (Sibling (Event.path k x) d) c))
        (cleanSite k x i (m u) d h))))
  exact and_congr Iff.rfl (and_congr (not_congr (D i le_rfl))
    (and_congr (not_congr (I i le_rfl)) (forall_congr' (fun d =>
      forall_congr' (fun l => or_congr (D d l.le) (I d l.le))))))
#print axioms cleanFirst
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
