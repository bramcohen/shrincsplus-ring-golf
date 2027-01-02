import Uniform2752LargeSweepTails
import Mathlib.Algebra.BigOperators.Fin
import Uniform2752LargeSweepPrefix
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
noncomputable section
set_option autoImplicit false
open Finset
variable {X : Type} [DecidableEq X] {n : ℕ}

/-- Every head chooses an available tail, with no tail chosen twice. -/
def partialMatching (A : Finset X) (f : Fin n → Option X) : Prop :=
  distinct f ∧ ∀ i x, f i = some x → x ∈ A

theorem partial_none (A : Finset X) (f : Fin n → Option X) :
    partialMatching A (Fin.cons none f) ↔ partialMatching A f := by
  constructor
  · rintro ⟨d,h⟩
    refine ⟨fun i j x hi hj => Fin.succ_injective _ (d i.succ j.succ x ?_ ?_),?_⟩
    · simpa using hi
    · simpa using hj
    · intro i x hx
      exact h i.succ x (by simpa using hx)
  · rintro ⟨d,h⟩
    constructor
    · intro i j x
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp
      exact fun hi hj => d _ _ x hi hj
    · intro i
      cases i using Fin.cases <;> simp
      exact h _

theorem partial_some (A : Finset X) (a : X) (f : Fin n → Option X) :
    partialMatching A (Fin.cons (some a) f) ↔ a ∈ A ∧ partialMatching (A.erase a) f := by
  constructor
  · rintro ⟨d,h⟩
    refine ⟨h 0 a (by simp),fun i j x hi hj => Fin.succ_injective _ (d i.succ j.succ x ?_ ?_),?_⟩
    · simpa using hi
    · simpa using hj
    · intro i x hx
      refine mem_erase.mpr ⟨?_,h i.succ x (by simpa using hx)⟩
      rintro rfl
      exact Fin.succ_ne_zero i (d _ _ x (by simpa using hx) (by simp))
  · rintro ⟨ha,d,h⟩
    constructor
    · intro i j x
      cases i using Fin.cases <;> cases j using Fin.cases
      · intros; rfl
      · rename_i j
        simp only [Fin.cons_zero,Fin.cons_succ,Option.some.injEq]
        rintro rfl hj
        exact False.elim ((mem_erase.mp (h j _ hj)).1 rfl)
      · rename_i i
        simp only [Fin.cons_zero,Fin.cons_succ,Option.some.injEq]
        rintro hi rfl
        exact False.elim ((mem_erase.mp (h i _ hi)).1 rfl)
      · rename_i i j
        simp only [Fin.cons_succ]
        exact fun hi hj => congrArg Fin.succ (d i j x hi hj)
    · intro i x hx
      cases i using Fin.cases with
      | zero => simp at hx; exact hx ▸ ha
      | succ i => exact (mem_erase.mp (h i x (by simpa using hx))).2
end
noncomputable section
set_option autoImplicit false
open Finset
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
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
