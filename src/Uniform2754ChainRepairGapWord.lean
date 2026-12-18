import Uniform2754ChainRepairGapBox
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Cut Uniform2754.HighSource
variable {k : Fin 3} {n j : ℕ}
def fixedCell (j b : ℕ) (z : Core k) (r : Ranks (Fin n))
    (P : Occurrence) (a : Fin n → Core k) :=
  entered (routeOf k z) b (resample k n j P z) b r false (routeOf k ∘ a)

theorem fixedAvg (j : ℕ) (i : Fin 11) (z : Core k) (e : Bool) (r : Ranks (Fin n))
    (P : Occurrence) (a : Fin n → Core k) :
    entered (routeOf k z) i.val (resample k n j P z) i.val r e (routeOf k ∘ a) =
      Masks.ind (priorDuty z i.val e a) *
        avg (fun y : Row (Fin n) i => fixedCell j (i.val+1) z (put i y r) P a) := by
  rw [enterEq,expand i]
  have q : priorDuty z (i.val+1) false a := by simp [priorDuty]
  simp only [fixedCell,enterEq,clampPut,show Masks.ind (priorDuty z (i.val+1) false a)=1
    from if_pos q,one_mul]

theorem volPos (j b : ℕ) (z : Core k) (r : Ranks (Fin n)) : 0<volume j b z r := by
  have h {A : Type} [Fintype A] (P : A → Prop) (x : A) (e : P x) :
      0<avg fun a => Masks.ind (P a) := by
    let : Nonempty A := ⟨x⟩
    unfold avg
    refine div_pos (sum_pos' ?_ ⟨x,mem_univ _,?_⟩) (by positivity)
    · intro a _;unfold Masks.ind;split <;> norm_num
    simp [Masks.ind,e]
  exact mul_pos (h _ r (fun _ _ => ⟨rfl,rfl⟩)) (h _ z ⟨rfl,fun _ _ => rfl⟩)

theorem cellPrice (j b : ℕ) (z : Core k) (r : Ranks (Fin n)) (P : Occurrence)
    (T A : Fin n → Finset (Core k)) (l : ∀ a,T a⊆A a) (M : Fin n → ℚ) (q : ℚ)
    (price : avg (fun y => probability (fun h : Bucket n =>
        targetCore j b z r.2 y ∧ history (fun a => ownerCore k (A a) (ownerRank b r a)) h ∧
          P k n h y))  ≤ 
      volume j b z r * (∏ a,M a / (Fintype.card (Core k):ℚ)) * q) :
    ∑ a∈Fintype.piFinset T,fixedCell j b z r P a  ≤  (∏ a,M a)*q := by
  let : Nonempty (Core k) := ⟨z⟩
  have h := le_trans (avgMono fun x => probMono
    (show ∀ a,localEvent j b z false r T P x a →
      targetCore j b z r.2 x ∧ history (fun i => ownerCore k (A i) (ownerRank b r i)) a ∧ P k n a x from by
      intro a e
      obtain ⟨s,t,_,u⟩ := (boxEq _ _ _ _ _ _ _ _ _).mp e
      exact ⟨s,fun i => ⟨l i (t i).1,(t i).2⟩,u⟩)) price
  rw [localPrice,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,←mul_div_assoc,div_mul_eq_mul_div] at h
  exact le_of_mul_le_mul_left
    ((div_le_div_iff_of_pos_right (by positivity)).mp h |>.trans (le_of_eq (mul_assoc ..)))
    (volPos j b z r)
#print axioms cellPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
