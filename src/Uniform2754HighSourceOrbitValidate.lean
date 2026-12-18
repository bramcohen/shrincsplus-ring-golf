import Uniform2754HighSourceOrbitVoucher
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 19000
set_option linter.constructorNameAsVariable false
variable {n m : ℕ} (k : Fin 3) (y : Ticket)
    (p : Ticket → Path) (c : ℕ) (v : Allocation k y n m)

private theorem collectLines {I A : Type} [Fintype I] [Fintype A] [DecidableEq A] (P : I → Prop)
    (code : I → A) (amount : A → ℚ)
    (nn : ∀ a,0≤amount a) (ok : ∀ i,P i → 1≤amount (code i))
    (uniq : ∀ i,P i → ∀ j,P j → code i=code j → i=j) :
    ∑ i,Masks.ind (P i) ≤ ∑ a,amount a := by
  let S := univ.filter P
  have h : Set.InjOn code S := by
    intro i hi j hj
    exact uniq i (mem_filter.mp hi).2 j (mem_filter.mp hj).2
  have t := sum_le_sum_of_subset_of_nonneg (subset_univ (S.image code))
    (f:=amount) (fun a _ _ => nn a)
  rw [sum_image h] at t
  have eq : ∑ i,Masks.ind (P i)=∑ _ ∈ S,(1:ℚ) := by simp [Masks.ind,S]
  rw [eq]
  exact le_trans (sum_le_sum fun i hi => ok i (mem_filter.mp hi).2) t

variable (u : Joint.Query) (a d : ℕ) (S : Split n u a d)
def includesLine (q : Labels n → Ticket) (j : Fin S.count) :=
   ∀ l,(S.lines j).H l (q l)

theorem separate (D : Finset (Bucket n)) (q : Labels n → Ticket)
    (code : Fin S.count → Voucher n m)
    (inside : ∀ j,includesLine u a d S q j → (pairDraw n q).1∈D)
    (valid : ∀ j,includesLine u a d S q j →
       1 ≤ stamp k y p c v (pairDraw n q).1 (pairDraw n q).2 (code j))
    (uniq : ∀ j,includesLine u a d S q j → ∀ l,includesLine u a d S q l →
      code j=code l → j=l) :
    beforeLate u a d S q ≤ onSection D (admission k y p c v) q := by
  have e (j : Fin S.count) :
      poolMask (S.lines j).H q = Masks.ind (includesLine u a d S q j) := by
    by_cases h : includesLine u a d S q j
    · rw [show Masks.ind (includesLine u a d S q j)=1 by simp [Masks.ind,h]]
      exact prod_eq_one (fun l _ => by simp [Masks.ind,h l])
    rw [show Masks.ind (includesLine u a d S q j)=0 by simp [Masks.ind,h]]
    unfold includesLine at h
    push Not at h
    obtain ⟨l,nl⟩ := h
    exact prod_eq_zero (mem_univ l) (by simp [Masks.ind,nl])
  unfold beforeLate onSection
  simp_rw [e]
  split
  · rw [←stampSum]
    exact collectLines _ code _ (stampPos _ _ _ _ _ _ _) valid uniq
  next h =>
    exact le_of_eq (sum_eq_zero fun j _ => by
      simp [Masks.ind,show ¬includesLine u a d S q j from fun z => h (inside j z)])
#print axioms separate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
