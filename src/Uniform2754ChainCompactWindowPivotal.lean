import Uniform2754ChainCompactWindowPlan
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Length.Pivotal
open Finset Function
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option Elab.async false
set_option maxRecDepth 22000
variable {I X B : Type} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X] [Fintype B]
    {C : I → X → B → Prop} {A : I → X}

def live (C : I → X → B → Prop) (A : I → X) := ∀ b, ∃ i,C i (A i) b

def key (C : I → X → B → Prop) (A : I → X) (i : I) :=
    ∃ b, ∀ j,j ≠ i → ¬ C j (A j) b

theorem keep (i : I) (x : X) : key C (update A i x) i ↔ key C A i := by
  exact exists_congr fun b => forall_congr' fun j => forall_congr' fun h =>
    by rw [update_of_ne h]

theorem free (i : I) (absent : ¬ key C A i) (x : X) :
    live C (update A i x) := by
  intro b
  by_contra no
  refine absent ⟨b,fun j h v => no ⟨j,?_⟩⟩
  rw [update_of_ne h];exact v

theorem count (S : Finset I) (h : live C A) :
    (S.filter (key C A)).card ≤ Fintype.card B := by
  choose f hf using h
  have sub : S.filter (key C A) ⊆ univ.image f := by
    intro i hi
    obtain ⟨b,u⟩ := (mem_filter.mp hi).2
    refine mem_image.mpr ⟨b,mem_univ _,?_⟩
    exact Classical.byContradiction fun ne => u _ ne (hf b)
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

variable {R : I → X → Prop} {W : (I → X) → ℚ} {base premium : I → ℚ}

def fare (C : I → X → B → Prop) (A : I → X) (base premium : I → ℚ) (i : I) :=
  base i + (if key C A i then premium i else 0)

theorem pivotalMass (S : Finset I) {cap : ℚ}
    (nn : ∀ A,0≤W A) (support : ∀ A,W A ≠ 0 → live C A)
    (sumBound : ∀ T : Finset I,T ⊆ S → T.card ≤ Fintype.card B →
      (∑ i ∈ S,base i)+(∑ i ∈ T,premium i) ≤ cap)
    (localPrice : ∀ i ∈ S,∀ a,
      (∑ x,if R i x then W (update a i x) else 0) ≤
        fare C a base premium i * (∑ x,W (update a i x))) :
    (∑ i ∈ S, ∑ a, if R i (a i) then W a else 0) ≤ cap * ∑ a,W a := by
  have one (i) (hi : i ∈ S) :
      (∑ a, if R i (a i) then W a else 0) ≤ ∑ a, fare C a base premium i * W a := by
    rw [←one_mul (∑ a, fare C a base premium i * W a)]
    apply pivot_bound _ _ i
    intro a
    simpa only [fare,keep,update_self,one_mul,←mul_sum] using localPrice i hi a
  refine (sum_le_sum one).trans ?_
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro a _
  rw [←sum_mul]
  by_cases zero : W a=0
  · rw [zero,mul_zero,mul_zero]
  apply mul_le_mul_of_nonneg_right _ (nn a)
  unfold fare
  rw [sum_add_distrib,←sum_filter]
  exact sumBound _ (filter_subset _ _) (count S (support _ zero))

#print axioms pivotalMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Length.Pivotal
