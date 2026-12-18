import Uniform2754ChainRepairGapCut
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {H : Type} {b : ℕ} {g : H → Status} {r : H → Choice}
def mark4 : Marks H := fun a j => decide (four a j)
theorem safe4 : safe (mark4 (H:=H)) := by
  intro a j
  refine ⟨(allPaid (a j)).1,?_⟩
  intro h p
  exact decide_eq_true ⟨h,fun k _ => by simp [edge,p]⟩

def Limit4 (b : ℕ) (g : H → Status) := Restrict b g ∧ ∀ j, badge (g j) ≠ 2

theorem uniqueTag4 (h : ∀ j k, four r j → four r k → j=k)
    (j k : H) (v : premium (r j).radius (mark4 r j) ≠ 1)
    (t : premium (r j).radius (mark4 r j)=premium (r k).radius (mark4 r k)) : j=k := by
  have p : mark4 r j=true := by by_contra z;simp [premium,z] at v
  have q : mark4 r k=true := by by_contra z;apply v;rw [t];simp [premium,z]

  exact h _ _ (of_decide_eq_true p) (of_decide_eq_true q)
theorem persist4 (h : Restrict b g) (u : ∀ j k, four r j → four r k → j=k)
    (l : ∀ j, (r j).shape=.dark → (g j).live=false) :
    Restrict (b+1) (afterwards b g mark4 r) := by
  refine ⟨fun j => legalAfter (h.1 j) _ _,?_⟩
  intro j k e q m n
  simp only [afterwards,newAge (h.1 _) (l _)] at e q
  simp only [afterwards,Status.after] at m n
  have v (i) (x : (r i).shape=.dark) : 0 < ageAt b (g i) := by
    have v := (legalAge (h.1 i)).1
    have := l i x
    exact Nat.pos_of_ne_zero (fun d => Bool.false_ne_true (this.symm.trans (v.mp d)))
  by_cases a : (r j).shape=.dark <;> by_cases c : (r k).shape=.dark <;>
    by_cases d : ((r j).shape.atSlot 3).live=true <;> by_cases t : ((r k).shape.atSlot 3).live=true <;>
    simp only [a,c,d,t,if_true,if_false,Bool.false_eq_true] at e q m n <;> first
    | exact uniqueTag4 u j k m n
    | exact h.2 j k (by omega) (by omega) m n
    | exact (m rfl).elim
    | have := v j (by assumption);omega
    | have := v k (by assumption);omega
    | omega


theorem keep4 (h : Limit4 b g) (u : ∀ j k, four r j → four r k → j=k)
    (l : ∀ j, (r j).shape=.dark → (g j).live=false) :
    Limit4 (b+1) (afterwards b g mark4 r) := by
  refine ⟨persist4 h.1 u l,fun j => ?_⟩
  unfold afterwards Status.after
  split_ifs
  · exact h.2 j
  · decide
  by_cases e : four r j
  · simp [badge,premium,mark4,e,e.1]
  simp [badge,premium,mark4,e]
variable [Fintype H] [DecidableEq H]
theorem reachable4 (u b : ℕ) (x : Bits 4) (i j : Bool) (g : H → Status)
    (h : Limit4 b g) {F G : Local H}
    (p : ∀ i j k, Limit4 (b+1) k → F i j k ≤ G i j k) :
    linear u b x mark4 F i j g ≤ linear u b x mark4 G i j g := by
  unfold linear advanceFee jointSum quoteWord
  apply sum_le_sum
  intro d _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro l _
  apply sum_le_sum
  intro y _
  apply sum_le_sum
  intro z _
  have o := keep4 h (onlyFour y) (fun t => noIdle (y:=picked y t) (s:=g t)
    (u:=u) (f:=stencil b x) (l:=role l t) (List.get_mem ..))
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (p _ _ _ o) (nonnegAvg _)) (prod_nonneg fun _ _ => costPos ..)


#print axioms reachable4
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
