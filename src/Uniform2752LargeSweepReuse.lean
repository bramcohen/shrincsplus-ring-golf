import Uniform2752LargeSweepPartial
import Uniform2752LargeSweepPrefix

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {S L X : Type} [Fintype L] [Fintype X] [DecidableEq X] {n : ℕ}

def unitPrice (v : Contact S L X) : Option X → ℚ
  | none => v.base
  | some x => v.excess x

open scoped Classical in
def matchTotal (v : Fin n → Contact S L X) (A : Finset X) : ℚ :=
  ∑ f : Fin n → Option X, if partialMatching A f then ∏ i, unitPrice (v i) (f i) else 0

theorem matchTotal_eq (v : Fin n → Contact S L X) (A : Finset X) :
    matchTotal v A = reuse (List.ofFn v) A := by
  classical
  induction n generalizing A with
  | zero =>
    have all : ∀ f : Fin 0 → Option X, partialMatching A f :=
      fun _ => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    simp [matchTotal,all,reuse]
  | succ n ih =>
    rw [List.ofFn_succ,reuse,← ih]
    simp_rw [← ih]
    unfold matchTotal
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Option X))
      (fun f => if partialMatching A f then ∏ i, unitPrice (v i) (f i) else 0),
      Fintype.sum_prod_type,Fintype.sum_option]
    have ce (o : Option X) (g : Fin n → Option X) :
        Fin.consEquiv (fun _ : Fin (n+1) => Option X) (o,g) = Fin.cons o g := rfl
    simp only [ce]
    apply congrArg₂ (· + ·)
    · simp only [partial_none,Fin.prod_univ_succ,Fin.cons_zero,
        Fin.cons_succ,unitPrice,mul_sum,mul_ite,mul_zero]
    · have filt : univ.filter (fun x => x ∈ A) = A := by ext; simp
      refine Eq.trans ?_ (sum_congr filt (fun _ _ => rfl))
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : x ∈ A
      · simp only [partial_some,h,true_and,if_true,
          Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,unitPrice,mul_sum,mul_ite,mul_zero]
      · simp [partial_some,h]

theorem assignment_matching (v : Fin n → Contact S L X) (s : S) (A : Finset X)
    (ok : legal (List.ofFn v) s A) :
    assignments (List.ofFn v) s ≤ matchTotal v A :=
  (prefix_bound _ _ _ ok).trans_eq (matchTotal_eq v A).symm

#print axioms assignment_matching
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
