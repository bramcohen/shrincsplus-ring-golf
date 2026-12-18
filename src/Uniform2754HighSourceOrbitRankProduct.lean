import Uniform2754HighSourceOrbitMiss
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000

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
