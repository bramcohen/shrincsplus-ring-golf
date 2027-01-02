import Uniform2754HighSourceOrbitCappedQuote
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
section
abbrev WordMask := Finset (Fin 4)
def difference (G : WordMask → ℚ) (m : WordMask) :=
  ∑ D ∈ (univ \ m).powerset,(-1:ℚ)^D.card*G (m∪D)

theorem inversion (H R M : WordMask) :
    (∑ D ∈ R.powerset,(-1:ℚ)^D.card*Masks.ind (M∪D ⊆ H)) =
      Masks.ind (M⊆H ∧ Disjoint R H) := by
  induction R using Finset.induction_on generalizing M with
  | empty => simp
  | @insert i R h ih =>
    rw [sum_powerset_insert h,ih]
    have u : (∑ D ∈ R.powerset,(-1:ℚ)^(insert i D).card*Masks.ind (M∪insert i D ⊆ H)) =
        - ∑ D ∈ R.powerset,(-1:ℚ)^D.card*Masks.ind (insert i M∪D ⊆ H) := by
      rw [←sum_neg_distrib]
      apply sum_congr rfl
      intro D d
      rw [card_insert_of_notMem (fun e => h (mem_powerset.mp d e)),pow_succ,
        union_insert,insert_union]
      ring
    rw [u,ih]
    by_cases a : i∈H <;> simp [disjoint_insert_left,insert_subset_iff,Masks.ind,a] <;> ring

theorem exactMiss (H M : WordMask) :
    difference (fun A => Masks.ind (A⊆H)) M=Masks.ind (H=M) := by
  rw [difference,inversion]
  apply congrArg Masks.ind
  apply propext
  constructor
  · rintro ⟨sub,d⟩
    exact Subset.antisymm (fun i hi => by
      by_contra n
      exact disjoint_left.mp d (mem_sdiff.mpr ⟨mem_univ _,n⟩) hi) sub
  rintro rfl
  exact ⟨Subset.rfl,disjoint_left.mpr fun _ h m => (mem_sdiff.mp h).2 m⟩

theorem recoverMiss {X : Type} [Fintype X] (H : X → WordMask) (M : WordMask) (f : X → ℚ) :
    difference (fun A => ∑ x,f x*Masks.ind (A⊆H x)) M = ∑ x,f x*Masks.ind (H x=M) := by
  simp_rw [←exactMiss]
  unfold difference
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun D _ => mul_left_comm _ _ _
#print axioms recoverMiss
end

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
    (weight : I → X → ℚ) (miss : I → X → WordMask) (live : I → X → Bool)
def uncovered (b : I → X) : WordMask :=
    univ.filter fun t => ∀ i,t∈miss i (b i)
def remains (b : I → X) := univ.filter fun i => live i (b i)=true

theorem subsetUncovered (A : WordMask) (b : I → X) :
    A⊆uncovered miss b ↔ ∀ i,A⊆miss i (b i) := by
  constructor
  · exact fun h i t ht => (mem_filter.mp (h ht)).2 i
  exact fun h t ht => mem_filter.mpr ⟨mem_univ _,fun i => h i ht⟩

def roleFactor (S : Finset I) (A : WordMask) (i : I) (x : X) :=
  weight i x * Masks.ind ((i∈S ↔ live i x=true) ∧ A⊆miss i x)
def factors (S : Finset I) (A : WordMask) :=
  ∏ i,∑ x,roleFactor weight miss live S A i x

theorem rollProduct (S : Finset I) (A : WordMask) (b : I → X) :
    (∏ i,roleFactor weight miss live S A i (b i)) =
    ((∏ i,weight i (b i))*Masks.ind (remains live b=S))*Masks.ind (A⊆uncovered miss b) := by
  let P := fun i => (i∈S ↔ live i (b i)=true) ∧ A⊆miss i (b i)
  have eq : (∀ i,P i) ↔ remains live b=S ∧ A⊆uncovered miss b := by
    rw [subsetUncovered]
    constructor
    · intro h
      refine ⟨?_,fun i => (h i).2⟩
      ext i
      simpa [remains] using (h i).1.symm
    rintro ⟨rfl,h⟩ i
    exact ⟨by simp [remains],h i⟩
  unfold roleFactor
  rw [prod_mul_distrib,mul_assoc]
  apply congrArg ((∏ i,weight i (b i)) * ·)
  by_cases h : ∀ i,P i
  · rw [prod_eq_one (fun i _ => show Masks.ind (P i)=1 by simp [Masks.ind,h i])]
    simp [Masks.ind,(eq.mp h).1,(eq.mp h).2]
  have z := mt eq.mpr h
  push Not at h
  obtain ⟨i,d⟩ := h
  rw [prod_eq_zero (mem_univ i) (show Masks.ind (P i)=0 by simp [Masks.ind,d])]
  by_cases g : remains live b=S
  · simp [Masks.ind,g,show ¬A⊆uncovered miss b from fun v => z ⟨g,v⟩]
  simp [Masks.ind,g]

theorem exactProduct (S : Finset I) (M : WordMask) :
    difference (factors weight miss live S) M =
      ∑ b : I → X,((∏ i,weight i (b i))*Masks.ind (remains live b=S))*Masks.ind (uncovered miss b=M) := by
  rw [←recoverMiss]
  apply congrArg (fun f => difference f M)
  funext A
  rw [factors,Fintype.prod_sum]
  exact sum_congr rfl fun b _ => rollProduct weight miss live S A b
#print axioms exactProduct
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
