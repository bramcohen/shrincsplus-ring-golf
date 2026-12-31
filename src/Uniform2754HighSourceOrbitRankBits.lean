import Uniform2754HighSourceOrbitRankAveraged
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
namespace Digits

def face (a b : Fin 5) (i : Fin 4) (d : Bool) : Prop :=
  (a.val ≤ i.val → i.val < b.val → d=true) ∧ (i.val=b.val → d=false)
def pattern (a b : Fin 5) (x : Fin 4 → Bool) : Prop :=
  ∀ i,face a b i (x i)

theorem separateBits (a b : Fin 5) :
    (∑ x : Fin 4 → Bool,Masks.ind (pattern a b x)) =
    ∏ i : Fin 4,∑ d : Bool,Masks.ind (face a b i d) := by
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  by_cases e : pattern a b x
  · rw [prod_eq_one (fun i _ => show Masks.ind (face a b i (x i))=1 by simp [Masks.ind,e i])]
    simp [Masks.ind,e]
  rw [show Masks.ind (pattern a b x)=0 by simp [Masks.ind,e]]
  unfold pattern at e
  push Not at e
  obtain ⟨i,h⟩ := e
  exact (prod_eq_zero (mem_univ i) (by simp [Masks.ind,h])).symm

theorem bitChoices (a b : Fin 5) (i : Fin 4) (h : a ≤ b) :
    (∑ d : Bool,Masks.ind (face a b i d)) =
      if a.val ≤ i.val ∧ i.val ≤ b.val then 1 else 2 := by
  by_cases e : i.val = b.val
  · have _m : a.val ≤ i.val := by omega
    simp [Masks.ind,face,e,show a.val≤b.val from h]
  by_cases m : a.val ≤ i.val ∧ i.val < b.val
  · simp [Masks.ind,face,e,m.1,m.2,m.2.le]
  have n : ¬(a.val ≤ i.val ∧ i.val ≤ b.val) := by omega
  have d : a.val ≤ i.val → ¬i.val < b.val := fun v y => m ⟨v,y⟩
  rw [if_neg n]
  by_cases f : a.val ≤ i.val
  · simp [Masks.ind,face,e,d f] <;> norm_num
  simp [Masks.ind,face,e,f] <;> norm_num

theorem bitMass (a b : Fin 5) (h : a ≤ b) :
    (∑ x : Fin 4 → Bool,Masks.ind (pattern a b x))/16 =
       1/(2:ℚ)^(min (b.val+1) 4-a.val) := by
  rw [separateBits]
  simp_rw [fun i => bitChoices a b i h]
  have sizes : ∀ i j : Fin 5, i ≤ j →
    (∏ u : Fin 4, if i.val ≤ u.val ∧ u.val ≤ j.val then 1 else 2 : ℕ) *
    2^(min (j.val+1) 4-i.val)=16 := by decide +kernel
  have q := sizes a b h
  rw [div_eq_div_iff (by norm_num) (by positivity),one_mul]
  exact_mod_cast q
#print axioms bitMass
end Digits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
