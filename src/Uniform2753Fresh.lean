import Uniform2753Reduced

namespace Uniform2753.Residues
open ShrincsGolfCandidate.Match Finset
open scoped Classical
noncomputable section

variable {P γ Ω : Type} [Fintype P] [Nonempty P] [Fintype γ] [DecidableEq γ] [Fintype Ω]
abbrev Limb (l : ℕ) := Fin (2^64) × Fin (2^l)

theorem fresh_pair {l m n T : ℕ} (hm : 0 < m)
    (split : Ω ≃ P × (γ → Limb l))
    (address : P → (Fin n ⊕ Fin n) → γ)
    (bad : Ω → Prop)
    (distinct : ∀ p h, bad (split.symm (p,h)) → Function.Injective (address p))
    (short : ∀ p h, bad (split.symm (p,h)) →
       cnt (fun i => matchLabel (2^64) l m hm (h (address p (.inl i))))
           (fun i => matchLabel (2^64) l m hm (h (address p (.inr i)))) < T) :
    pr bad ≤ Failed l m n T hm := by
  classical
  rw [← pr_equiv split.symm bad]
  apply pr_prod_le
  intro p
  by_cases ok : Function.Injective (address p)
  case neg =>
    have none : ∀ h, ¬bad (split.symm (p,h)) := fun h b => ok (distinct p h b)
    apply le_trans _ (pr_nonneg _)
    simp [pr, none]
  let E := Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) (Limb l)
  let B := fun v : (Fin n → Limb l) × (Fin n → Limb l) =>
    cnt (matchLabel (2^64) l m hm ∘ v.1) (matchLabel (2^64) l m hm ∘ v.2) < T
  have hb : Bal (id : Limb l → Limb l) := by
    intro r
    have h : univ.filter (fun x => id x = r) = {r} := by ext x; simp
    rw [h, card_singleton, one_mul]
  refine le_trans (pr_mono (Q := fun h => B (E (h ∘ address p))) (short p)) ?_
  change _ ≤ pr B
  rw [← pr_equiv E B]
  exact le_of_eq (ex_pull id hb (address p) ok
    (fun f => @ite ℝ (B (E f)) (Classical.propDecidable _) 1 0))

#print axioms fresh_pair
end
end Uniform2753.Residues
