import Uniform2754ChainCompactWindowBank
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Length.Minimal
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option Elab.async false
variable {I : Type} [DecidableEq I]

theorem combine (A B : Finset I) (dis : Disjoint A B) (f : Finset I → ℚ) :
    (∑ U ∈ (A ∪ B).powerset, f U) =
      ∑ a ∈ A.powerset, ∑ b ∈ B.powerset, f (a ∪ b) := by
  have left (a b : Finset I) (ha : a ⊆ A) (hb : b ⊆ B) : (a ∪ b) ∩ A=a := by
    ext i
    simp only [mem_inter,mem_union]
    exact ⟨fun ⟨h,k⟩ => h.resolve_right fun y => disjoint_left.mp dis k (hb y),
      fun h => ⟨Or.inl h,ha h⟩⟩
  have right (a b : Finset I) (ha : a ⊆ A) (hb : b ⊆ B) : (a ∪ b) ∩ B=b := by
    ext i
    simp only [mem_inter,mem_union]
    exact ⟨fun ⟨h,k⟩ => h.resolve_left fun y => disjoint_left.mp dis (ha y) k,
      fun h => ⟨Or.inr h,hb h⟩⟩
  rw [←sum_product']
  symm
  apply sum_bij (fun x _ => x.1 ∪ x.2)
  · intro x hx
    obtain ⟨u,v⟩ := mem_product.mp hx
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp u) (mem_powerset.mp v))
  · intro x hx y hy e
    obtain ⟨u,v⟩ := mem_product.mp hx
    obtain ⟨w,z⟩ := mem_product.mp hy
    exact Prod.ext
      ((left _ _ (mem_powerset.mp u) (mem_powerset.mp v)).symm.trans
        ((congrArg (· ∩ A) e).trans (left _ _ (mem_powerset.mp w) (mem_powerset.mp z))))
      ((right _ _ (mem_powerset.mp u) (mem_powerset.mp v)).symm.trans
        ((congrArg (· ∩ B) e).trans (right _ _ (mem_powerset.mp w) (mem_powerset.mp z))))
  · intro U h
    refine ⟨(U ∩ A,U ∩ B),mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩,?_⟩
    exact (inter_union_distrib_left U A B).symm.trans (inter_eq_left.mpr (mem_powerset.mp h))
  intro x hx
  rfl

theorem bySize (A : Finset I) (f : ℕ → ℚ) :
    (∑ a ∈ A.powerset, f a.card) =
      ∑ i ∈ range (A.card+1),(A.card.choose i:ℚ)*f i := by
  rw [sum_powerset]
  exact sum_congr rfl fun i _ => (sum_powersetCard i A f).trans (nsmul_eq_mul _ _)

/-- The scalar contribution f k already includes k! for the distinct supporting masks.
Only the choices of ordinary and recently released labels remain here. -/
theorem grouped (A B : Finset I) (dis : Disjoint A B) (f : ℕ → ℚ) (g : ℚ) :
    (∑ U ∈ (A ∪ B).powerset, f U.card * ∏ i ∈ U, if i ∈ B then g else 1) =
      ∑ i ∈ range (A.card+1),(A.card.choose i:ℚ) *
        ∑ j ∈ range (B.card+1),(B.card.choose j:ℚ) * (f (i+j) * g^j) := by
  rw [combine A B dis,←bySize A (fun i => ∑ j ∈ range (B.card+1),
    (B.card.choose j:ℚ) * (f (i+j)*g^j))]
  refine sum_congr rfl fun a ha => ?_
  rw [←bySize B (fun j => f (a.card+j)*g^j)]
  refine sum_congr rfl fun b hb => ?_
  have sub := mem_powerset.mp ha
  have sub' := mem_powerset.mp hb
  have d := dis.mono sub sub'
  rw [card_union_of_disjoint d,prod_union d]
  have x : (∏ i ∈ a, if i ∈ B then g else 1)=1 := prod_eq_one fun i hi =>
    if_neg (fun z => disjoint_left.mp dis (sub hi) z)
  have y : (∏ i ∈ b, if i ∈ B then g else 1)=g^b.card :=
    (prod_congr rfl (g:=fun _ => g) (fun i hi => if_pos (sub' hi))).trans (prod_const _)
  rw [x,y,one_mul]

#print axioms grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Length.Minimal
