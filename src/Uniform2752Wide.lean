import Uniform2752Clash
namespace Uniform2752.Clash
open ShrincsGolfCandidate.Match Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
variable {l : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ]

theorem groupClashWide {I : Type} [Fintype I] [LinearOrder I] (hl : l = 119 ∨ l = 120)
    (a : I → γ) (small : Fintype.card I ≤ 46340) :
    pr (fun h : γ → Limb l => ∃ x y, a x ≠ a y ∧
        limb (2^64) l (h (a y)) = limb (2^64) l (h (a x))) ≤ 1/2^96 := by
  let bad := fun p : I × I => fun h : γ → Limb l => a p.1 ≠ a p.2 ∧
    limb (2^64) l (h (a p.2)) = limb (2^64) l (h (a p.1))
  let S := univ.filter (fun p : I × I => p.1 < p.2)
  have bd : S.card ≤ 2^30 := by
    have d : Disjoint S (S.image Prod.swap) := by
      apply Finset.disjoint_left.mpr
      intro p hp h
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hp).2.not_ge (mem_filter.mp hq).2.le
    have hu := card_le_univ (S ∪ S.image Prod.swap)
    rw [card_union_of_disjoint d, card_image_of_injective _ (fun _ _ e =>
      by simpa using congrArg Prod.swap e), Fintype.card_prod] at hu
    have h := Nat.mul_le_mul small small
    omega
  have u := pr_exists S bad (1/2^126) (by
    rintro ⟨x,y⟩ _
    by_cases e : a x = a y
    · simp [bad,e,pr]
    · exact (pr_mono (fun _ h => h.2)).trans (pairClash hl _ _ e))

  have inc : ∀ h : γ → Limb l, (∃ x y, a x ≠ a y ∧
        limb (2^64) l (h (a y)) = limb (2^64) l (h (a x))) → ∃ t ∈ S, bad t h := by
    rintro h ⟨x,y,hne,he⟩
    rcases lt_trichotomy x y with lt|eq|gt
    · exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,lt⟩,hne,he⟩
    · exact False.elim (hne (congrArg a eq))
    · exact ⟨(y,x),mem_filter.mpr ⟨mem_univ _,gt⟩,hne.symm,he.symm⟩
  refine (pr_mono inc).trans (u.trans ?_)
  have c : (S.card : ℝ) ≤ 2^30 := by exact_mod_cast bd
  linarith
#print axioms groupClashWide
end
end Uniform2752.Clash
