import Uniform2753Fresh
namespace Uniform2753.Residues
open ShrincsGolfCandidate.Match Finset
open scoped Classical
noncomputable section
variable {l : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ]

theorem reducedAtom (hl : l = 119 ∨ l = 120) (z : Fin (131 * 2^l)) :
    pr (fun v : Limb l => limb (2^64) l v = z) ≤ 1/2^126 := by
  rw [pr_card]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (limbCard _ _ z))
    (Nat.cast_nonneg _)).trans ?_
  rcases hl with rfl|rfl <;> norm_num [Limb,Fintype.card_prod]

theorem pairClash (hl : l = 119 ∨ l = 120) (x y : γ) (hxy : x ≠ y) :
    pr (fun h : γ → Limb l => limb (2^64) l (h y) = limb (2^64) l (h x)) ≤ 1/2^126 := by
  let a : Bool → γ := fun b => if b then y else x
  have ha : Function.Injective a := by
    intro b c
    cases b <;> cases c <;> simp [a,hxy,Ne.symm hxy]
  let B := fun p : Limb l × Limb l => limb (2^64) l p.2 = limb (2^64) l p.1
  let E := Equiv.boolArrowEquivProd (Limb l)
  have hb : Bal (id : Limb l → Limb l) := by
    intro r
    have h : univ.filter (fun x => id x = r) = {r} := by ext x; simp
    rw [h,card_singleton,one_mul]
  have hp : pr B ≤ 1/2^126 := pr_prod_le _ _ (fun v => reducedAtom hl (limb _ _ v))
  rw [← pr_equiv E B] at hp
  exact le_trans (le_of_eq (ex_pull id hb a ha
    (fun f => @ite ℝ (B (E f)) (Classical.propDecidable _) 1 0))) hp

theorem groupClash {I : Type} [Fintype I] (hl : l = 119 ∨ l = 120)
    (a : I → γ) (small : Fintype.card I ≤ 32768) :
    pr (fun h : γ → Limb l => ∃ x y, a x ≠ a y ∧
        limb (2^64) l (h (a y)) = limb (2^64) l (h (a x))) ≤ 1/2^96 := by
  let bad := fun p : I × I => fun h : γ → Limb l => a p.1 ≠ a p.2 ∧
    limb (2^64) l (h (a p.2)) = limb (2^64) l (h (a p.1))
  have u := pr_exists univ bad (1/2^126) (by
    rintro ⟨x,y⟩ _
    by_cases e : a x = a y
    · simp [bad,e,pr]
    · exact (pr_mono (fun _ h => h.2)).trans (pairClash hl _ _ e))
  refine (pr_mono (fun h ⟨x,y,b⟩ => ⟨(x,y),mem_univ _,b⟩)).trans (u.trans ?_)
  rw [card_univ,Fintype.card_prod]
  have c : (Fintype.card I : ℝ) ≤ 32768 := by exact_mod_cast small
  push_cast
  nlinarith [mul_self_le_mul_self (Nat.cast_nonneg _) c]
#print axioms groupClash
end
end Uniform2753.Residues
