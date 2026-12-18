import Suffix
namespace Short2755.Primary.EndPairs
open ShrincsGolfCandidate.CodeW Finset
set_option maxHeartbeats 4000000
variable {U : ℕ}
def earlier (p q : Pth U) : Prop :=
  p.1 = q.1 ∧ ∀ i : Fin 14, i ≠ 12 → i ≠ 13 → p.2 i = q.2 i
def changeTwo (p : Pth U) (b : Fin 8 × Fin 8) : Pth U :=
  (p.1,Function.update (Function.update p.2 12 b.1) 13 b.2)
def choices (p : Pth U) := (univ : Finset (Fin 8 × Fin 8)).filter (fun b => b.1 ≠ p.2 12)
theorem count56 (p : Pth U) : (choices p).card = 56 := by
  have h : ∀ a : Fin 8, ((univ : Finset (Fin 8 × Fin 8)).filter
    (fun b => b.1 ≠ a)).card = 56 := by decide +kernel
  exact h _
theorem digits (p : Pth U) (b : Fin 8 × Fin 8) :
    ((changeTwo p b).2 12, (changeTwo p b).2 13) = b := by
  cases b
  simp [changeTwo,Function.update,show (12:Fin 14) ≠ 13 by decide]
  rfl
theorem injTwo (p : Pth U) : Function.Injective (changeTwo p) := by
  intro a b e
  exact (digits p a).symm.trans ((congrArg (fun q : Pth U =>
    (q.2 12,q.2 13)) e).trans (digits p b))

open scoped Classical in
theorem split56 (p : Pth U) (f : Pth U → ℚ) :
    (∑ q ∈ univ.filter (fun q => ¬samePrefix p q), f q) =
    (∑ q ∈ univ.filter (fun q => ¬earlier p q), f q) +
    ∑ b ∈ choices p, f (changeTwo p b) := by
  let s := univ.filter (fun q => ¬samePrefix p q)
  have out : s.filter (fun q => ¬earlier p q) = univ.filter (fun q => ¬earlier p q) := by
    ext q
    simp only [s,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun e => ⟨fun h => e ⟨h.1,fun i _ hi => h.2 i hi⟩,e⟩⟩
  have inside : s.filter (earlier p) = (choices p).image (changeTwo p) := by
    ext q
    simp only [s,mem_filter,mem_univ,true_and,mem_image,choices]
    constructor
    · rintro ⟨ne,h,hq⟩
      refine ⟨(q.2 12,q.2 13),?_,Prod.ext h (funext fun i => ?_)⟩
      · intro e
        apply ne
        refine ⟨h,fun i hi => ?_⟩
        by_cases t : i = 12
        · subst i; exact e.symm
        exact hq i t hi
      · by_cases a : i = 13
        · subst i; simp [changeTwo]
        by_cases b : i = 12
        · subst i; simp [changeTwo]
        simp [changeTwo,Function.update_of_ne a,Function.update_of_ne b,hq i b a]
    · rintro ⟨b,hb,rfl⟩
      refine ⟨fun h => hb ?_, rfl, fun i a c => ?_⟩
      · exact (congrArg Prod.fst (digits p b)).symm.trans (h.2 12 (by decide)).symm
      · exact ((Function.update_of_ne c _ _).trans (Function.update_of_ne a _ _)).symm
  rw [← sum_filter_add_sum_filter_not (s:=s) (p:=earlier p) f,inside,out,
      sum_image (injTwo p).injOn,add_comm]
#print axioms count56
#print axioms split56
end Short2755.Primary.EndPairs
