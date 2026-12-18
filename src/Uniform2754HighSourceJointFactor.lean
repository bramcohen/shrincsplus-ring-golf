import Uniform2754HighSourceJointFresh
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Contacts Batch Deck Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 12000
variable {n : ℕ} (R : Fin n → Release)
def preserved (H : Fin n → Ticket → Prop) :=
  ∀ i a b, known (R i).time (R i).cut a b → (H i a ↔ H i b)

theorem holdSymm {r : Release} {a b : Ticket} (e : holds r.prev r.cut a b) :
    holds r.prev r.cut b a :=
  ⟨fun j h => (e.1 j h).symm,fun j h => (e.2.1 j h).symm,e.2.2.symm⟩

theorem separate (H : Fin n → Ticket → Prop) (Q T : Bucket n → Prop)
    (past : preserved R H)
    (lift : ∀ a y, history H a → (∀ i, holds (R i).prev (R i).cut (y i) (a i)) → (Q a ↔ T y)) :
    probability (fun x => history H x ∧ Q x) =
      (∏ i, probability (H i)) * probability T := by
  rw [←historyProb,←pairProb]
  have w : probability (fun _ : Bucket n => True) = 1 := by simp [probability,Masks.ind,avgConst]
  rw [←mul_one (probability (fun x => history H x ∧ Q x)),←w,←pairProb]
  unfold probability avg
  rw [←Equiv.sum_comp (reassign R)]
  apply congrArg (· / _)
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  change Masks.ind ((history H (renew R x y) ∧ Q (renew R x y)) ∧ True) = Masks.ind (history H x ∧ T y)
  rw [and_true]
  apply congrArg Masks.ind
  apply propext
  have e : history H (renew R x y) ↔ history H x :=
    forall_congr' (fun i => past i _ _ (before (R i) (x i) (y i)))
  rw [e]
  apply and_congr_right
  intro h
  exact lift _ _ (e.mpr h) (fun i => holdSymm (r:=R i) (beyond (R i) (x i) (y i)))

theorem separatePins (k : Fin 3) (r : Fin n → Site)
    (H : Fin n → Ticket → Prop) (Q T : Bucket n → Prop)
    (past : preserved R H)
    (lift : ∀ a y, history H a → (∀ i, (Event.path k (a i)).site (R i).time.val=r i) →
      (∀ i, holds (R i).prev (R i).cut (y i) (a i)) → (Q a ↔ T y)) :
    probability (fun x => history (fun i a => H i a ∧ (Event.path k a).site (R i).time.val=r i) x ∧ Q x) =
      (∏ i, probability (fun a => H i a ∧ (Event.path k a).site (R i).time.val=r i)) * probability T := by
  apply separate R _ Q T
  · intro i a b e
    simp only [past i a b e,knownSite k e _ le_rfl]
  · intro a y h u
    exact lift a y (fun i => (h i).1) (fun i => (h i).2) u
#print axioms separatePins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
