import Uniform2754HighSourceJointAim
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Contacts Batch Deck Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

structure Release where
  time : Fin 46
  pos : 0 < time.val

def Release.prev (r : Release) : Fin 46 := ⟨r.time.val-1,by omega⟩
def Release.cut (r : Release) := r.time.val/4

variable (r : Release)
def graft (x y : Ticket) := deal.symm (Deck.append r.prev r.cut (deal x) (deal y))

theorem invol (x y : Ticket) : graft r (graft r x y) (graft r y x)=x := by
  simp only [graft,Equiv.apply_symm_apply,Deck.back,Equiv.symm_apply_apply]

theorem before (x y : Ticket) : known r.time r.cut (graft r x y) x := by
  unfold known graft
  rw [Equiv.apply_symm_apply]
  refine ⟨rfl,?_,fun j h => by simp [Deck.append,not_le_of_gt h]⟩
  intro j h
  have e : ¬ r.prev < j := by
    have u := r.pos
    simp only [Release.prev,Fin.lt_def] at *
    omega
  simp [Deck.append,e]

theorem beyond (x y : Ticket) : holds r.prev r.cut (graft r x y) y := by
  unfold holds graft
  rw [Equiv.apply_symm_apply]
  exact ⟨fun j h => by simp [Deck.append,h],fun j h => by simp [Deck.append,h],rfl⟩

variable {n : ℕ} (R : Fin n → Release)
def renew (x y : Bucket n) : Bucket n := fun f => graft (R f) (x f) (y f)
def reassign : Equiv.Perm (Bucket n × Bucket n) :=
  Function.Involutive.toPerm (fun z => (renew R z.1 z.2,renew R z.2 z.1))
    (by
      rintro ⟨x,y⟩
      exact Prod.ext (funext fun i => invol (R i) (x i) (y i))
        (funext fun i => invol (R i) (y i) (x i)))

theorem pairProb {A B : Type} [Fintype A] [Fintype B] (P : A → Prop) (Q : B → Prop) :
    probability (fun z : A × B => P z.1 ∧ Q z.2) = probability P * probability Q := by
  have h (a : A) (b : B) : Masks.ind (P a ∧ Q b) = Masks.ind (P a) * Masks.ind (Q b) := by
    unfold Masks.ind;split_ifs <;> simp_all
  unfold probability avg
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  simp only [h,←mul_sum,←sum_mul]
  ring

theorem refresh (P Q : Bucket n → Prop)
    (past : ∀ a b, (∀ i, known (R i).time (R i).cut (a i) (b i)) → (P a ↔ P b))
    (future : ∀ a b, (∀ i, holds (R i).prev (R i).cut (a i) (b i)) → (Q a ↔ Q b)) :
    probability (fun x => P x ∧ Q x) = probability P * probability Q := by
  have w : probability (fun _ : Bucket n => True) = 1 := by simp [probability,Masks.ind,avgConst]
  rw [←pairProb,←mul_one (probability (fun x => P x ∧ Q x)),←w,←pairProb]
  unfold probability avg
  rw [←Equiv.sum_comp (reassign R)]
  apply congrArg (· / _)
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  change Masks.ind ((P (renew R x y) ∧ Q (renew R x y)) ∧ True) = Masks.ind (P x ∧ Q y)
  rw [and_true,past (renew R x y) x (fun i => before (R i) (x i) (y i)),future (renew R x y) y (fun i => beyond (R i) (x i) (y i))]
#print axioms refresh
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
