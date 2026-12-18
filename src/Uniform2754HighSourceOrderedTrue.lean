import Uniform2754HighSourceOrderedKernelCoarse
import Uniform2754HighSourceOrderedSuper
/-!
Fine side arbitrary: the true bucket against the coarse model (amine-s1), step C1 of the coupling.  DRAFT, UNTESTED (not built).  No `sorry`.

`resolved_le` compared two helper CHAINS.  The real process is not a chain, only a family of laws: `trueLaw i : Res → ℚ` is the law of the resolution vector of helper `i`
(the pushforward of its ticket through the true resolution map) and `trueCover` the law of the cover's.  `fineP` is the probability that every required day has a resolver,
exactly `resolvedP`'s shape with these laws; `fineP_le` bounds it by the coarse model's `resolvedP` as soon as each true law is dominated.  So the whole coupling reduces to the per-helper
domination `Dominates (trueLaw i) (resLaw C' patW (st' i))` (step C2) and the cover's (step C3).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace OrderedChain
open Finset
noncomputable section

/-- The laws of the cover (index `none`) and of the helpers (index `some i`), arbitrary. -/
def fineO {q : ℕ} (cov : Res → ℚ) (hel : Fin q → Res → ℚ) : Option (Fin q) → Res → ℚ
  | none => cov
  | some i => hel i

/-- Probability that every day of `R` has a resolver, for arbitrary laws. -/
def fineP {q : ℕ} (R : Finset (Fin 4)) (cov : Res → ℚ) (hel : Fin q → Res → ℚ) : ℚ :=
  ∑ r : Option (Fin q) → Res, (∏ o, fineO cov hel o (r o)) * (if resolvedEvent R r then 1 else 0)

theorem fineP_le {Sg' : Type} (C' : Chain Sg') (hC' : C'.Good) (q : ℕ) (R : Finset (Fin 4))
    (patW : Pat → ℚ) (hp : ∀ x, 0 ≤ patW x) (st' : Fin q → Sg')
    (cov : Res → ℚ) (hel : Fin q → Res → ℚ) (hcov0 : ∀ r, 0 ≤ cov r) (hhel0 : ∀ i r, 0 ≤ hel i r)
    (hcov : Dominates cov (coverLaw C')) (hhel : ∀ i, Dominates (hel i) (resLaw C' patW (st' i))) :
    fineP R cov hel ≤ resolvedP C' q R patW st' := by
  unfold fineP resolvedP
  refine prod_dominates (μ := fineO cov hel) (ν := lawO C' patW st') (E := resolvedEvent R) ?_ ?_ ?_ ?_
  · intro o x
    cases o
    · exact hcov0 x
    · exact hhel0 _ x
  · intro o x
    cases o
    · exact coverLaw_nonneg C' hC' x
    · exact resLaw_nonneg C' hC' hp _ x
  · intro o
    cases o
    · exact hcov
    · exact hhel _
  · intro f g hfg hf
    unfold resolvedEvent at hf ⊢
    intro d hd
    obtain ⟨o, ho⟩ := hf d hd
    refine ⟨o, ?_⟩
    have h := hfg o d
    by_contra hne
    have hg : g o d = false := by simpa using hne
    rw [ho, hg] at h
    first
      | (simp at h; done)
      | exact absurd (Bool.le_iff_imp.mp h rfl) (by simp)
      | exact absurd h (by decide)

#print axioms fineP_le
end
end OrderedChain
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
