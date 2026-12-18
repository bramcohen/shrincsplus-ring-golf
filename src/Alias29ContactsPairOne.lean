import Alias29ContactsPairCertificate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10800

theorem noPair (e : Bool ↪ Fin 1) : False :=
  Bool.false_ne_true (e.injective (Subsingleton.elim _ _))

theorem lastOnly (d : Mask) (e : Labeling (needMask false d) (Fin 1)) :
    pending d=true ∨ paid false d=false := by
  have h : ¬(needMask false d).Nonempty := by
    rintro ⟨i,hi⟩
    exact Bool.false_ne_true (congrArg Prod.snd
      (e.injective (show e (⟨i,hi⟩,false)=e (⟨i,hi⟩,true) from Subsingleton.elim _ _)))
  by_cases v : d.Nonempty
  · obtain ⟨i,t⟩ := v
    by_cases y : i=3
    · subst i;left;simp [pending,t]
    exfalso;apply h
    refine ⟨⟨i.val+1,by omega⟩,?_⟩
    simp [needMask,t]
  right;simp [paid,v]

theorem singleExpected (u n : ℕ) (l : n≤11) (i j : Bool)
    (g : Fin 1 → Status) (h : i=true ∨ j=false) :
    expected u defer finalFee n i j g = 0 := by
  induction n generalizing i j g with
  | zero =>
    rw [expectedZero,average,avg]
    apply div_eq_zero_iff.mpr;left;apply sum_eq_zero
    intro x _
    rw [finalFee];split
    · exact sum_eq_zero fun e _ => (noPair e).elim
    split; simp_all; rfl
  | succ n ih =>
    rw [expectedSucc _ _ _ n (by omega),avg]
    apply div_eq_zero_iff.mpr;left;apply sum_eq_zero
    intro x _
    unfold linear advanceFee
    apply sum_eq_zero
    intro d _
    apply div_eq_zero_iff.mpr;left;apply sum_eq_zero
    intro e _
    cases i
    · have h0 := lastOnly d e
      have y : j=false := by simpa using h
      subst j
      apply sum_eq_zero
      intro a _
      apply sum_eq_zero
      intro z _
      simp only [quoteWord,ih (by omega) _ _ _ h0,mul_zero,mul_zero]
    have t : (0:Fin 4)∈needMask true d := by simp [needMask]
    exact (noPair ⟨fun z => e (⟨0,t⟩,z),fun _ _ u => congrArg Prod.snd (e.injective u)⟩).elim

theorem singleChecked (k : Fin 3) : Checked k 1 false := by
  have t := exactProof (H:=Fin 1) (Event.width k)
  refine ⟨exactFee _,⟨fun _ _ _ _ => t.zero ..,fun _ l _ _ _ _ => t.step _ l _ _ _⟩,?_⟩
  simp only [normalized,numerator,exactFee,singleExpected _ _ (by decide : 11-0≤11) false false _ (Or.inr rfl),
    mul_zero,sum_const_zero,zero_div]
  positivity
#print axioms singleChecked
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
