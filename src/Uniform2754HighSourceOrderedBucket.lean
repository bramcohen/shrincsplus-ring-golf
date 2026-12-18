import Uniform2754HighSourceOrderedJoint
import Uniform2754HighSourceOrderedFn
/-!
The bucket bound from per-helper joint domination (amine-s1), steps P2 / P3.  DRAFT, UNTESTED (not built).  No `sorry`.

* `Gfun R F f` : the bucket integrand on outcomes `f : Option (Fin q) → RE` (index `none` the cover, `some i` helper `i`): `indicator (every day of R has a resolver) * F (end statuses)`.
  It is nonnegative and monotone in the product order of `RE`, for ANY `F ≥ 0` (the end statuses are equal on both sides of `≤`).
* `bucket_dom` : if each index's true joint law is dominated by its model law, the true bucket sum is at most the model bucket sum (`prod_dominates_fn`).
* `dominates_sum` / `mix_dom` : a mixture over the helper's win pattern with the same nonnegative weights keeps domination.
* `modelBucket` : the model census kernel in recursion form (sum over the joint outcomes of the cover and the `q` helpers); its census-symmetry collapse to `block_kernel` is a separate counting identity.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace OrderedChain
open Finset
noncomputable section

/-- The bucket integrand. -/
def Gfun {q : ℕ} (R : Finset (Fin 4)) (F : (Fin q → St) → ℚ) (f : Option (Fin q) → RE) : ℚ :=
  (if resolvedEvent R (fun o => (f o).r) then 1 else 0) * F (fun i => (f (some i)).e)

theorem Gfun_nonneg {q : ℕ} (R : Finset (Fin 4)) (F : (Fin q → St) → ℚ) (hF0 : ∀ e, 0 ≤ F e)
    (f : Option (Fin q) → RE) : 0 ≤ Gfun R F f :=
  mul_nonneg (ite_nonneg zero_le_one le_rfl) (hF0 _)

theorem resolvedEvent_mono {q : ℕ} (R : Finset (Fin 4)) {a b : Option (Fin q) → Res}
    (hab : ∀ o, a o ≤ b o) : resolvedEvent R a → resolvedEvent R b := by
  intro hf
  unfold resolvedEvent at hf ⊢
  intro d hd
  obtain ⟨o, ho⟩ := hf d hd
  refine ⟨o, ?_⟩
  have h := hab o d
  by_contra hne
  have hg : b o d = false := by simpa using hne
  rw [ho, hg] at h
  first
    | (simp at h; done)
    | exact absurd (Bool.le_iff_imp.mp h rfl) (by simp)

theorem Gfun_mono {q : ℕ} (R : Finset (Fin 4)) (F : (Fin q → St) → ℚ) (hF0 : ∀ e, 0 ≤ F e)
    (f g : Option (Fin q) → RE) (hfg : ∀ o, f o ≤ g o) : Gfun R F f ≤ Gfun R F g := by
  have hee : (fun i => (f (some i)).e) = (fun i => (g (some i)).e) :=
    funext fun i => (hfg (some i)).2
  unfold Gfun
  rw [hee]
  by_cases hf : resolvedEvent R (fun o => (f o).r)
  · have hg : resolvedEvent R (fun o => (g o).r) :=
      resolvedEvent_mono R (fun o => (hfg o).1) hf
    rw [if_pos hf, if_pos hg]
  · rw [if_neg hf, zero_mul]
    exact mul_nonneg (ite_nonneg zero_le_one le_rfl) (hF0 _)

/-- **Bucket bound.**  Per-index joint domination gives the bucket bound for every nonnegative `F` of the end statuses. -/
theorem bucket_dom {q : ℕ} (R : Finset (Fin 4)) (F : (Fin q → St) → ℚ) (hF0 : ∀ e, 0 ≤ F e)
    (μ ν : Option (Fin q) → RE → ℚ) (hμ : ∀ o x, 0 ≤ μ o x) (hν : ∀ o x, 0 ≤ ν o x)
    (hd : ∀ o, Dominates (μ o) (ν o)) :
    ∑ f : Option (Fin q) → RE, (∏ o, μ o (f o)) * Gfun R F f ≤
    ∑ f : Option (Fin q) → RE, (∏ o, ν o (f o)) * Gfun R F f :=
  prod_dominates_fn μ ν hμ hν hd (Gfun R F) (Gfun_nonneg R F hF0) (Gfun_mono R F hF0)

/-- Domination is preserved by a nonnegative mixture. -/
theorem dominates_sum {α κ : Type} [Fintype α] [Preorder α] [Fintype κ] (w : κ → ℚ) (hw : ∀ k, 0 ≤ w k)
    (μ ν : κ → α → ℚ) (hd : ∀ k, Dominates (μ k) (ν k)) :
    Dominates (fun x => ∑ k, w k * μ k x) (fun x => ∑ k, w k * ν k x) := by
  intro U hU
  rw [Finset.sum_comm, Finset.sum_comm (s := U)]
  simp_rw [← Finset.mul_sum]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hd k U hU) (hw k)

/-- A helper's joint law averaged over its win pattern (`patW`), true against model. -/
theorem mix_dom {H : Pat → Type} [∀ pat, Fintype (H pat)] (st : ∀ pat, TrueStep (H pat))
    (R : Pat → Rows) (hR : ∀ pat, (R pat).Good) (hb : ∀ pat, TrueStepBounds (st pat) (R pat) pat)
    (h0 : ∀ pat, H pat) (patW : Pat → ℚ) (hp : ∀ x, 0 ≤ patW x) (s0 : St) (p0 : Res)
    (hs : ∀ pat, (st pat).stat (h0 pat) = s0) (hpre : ∀ pat, (st pat).pre (h0 pat) = p0) :
    Dominates (fun x => ∑ pat, patW pat * trueJ (st pat) (h0 pat) x)
      (fun x => ∑ pat, patW pat * modelJ (R pat) pat s0 p0 x) := by
  refine dominates_sum patW hp _ _ fun pat => ?_
  have := joint_dom (st pat) (hR pat) (hb pat) (h0 pat)
  rw [hs pat, hpre pat] at this
  exact this

/-- The empty prefix: no day resolved yet. -/
def emptyRes : Res := fun _ => false

/-- The cover as a law on `RE` (its end status is the dummy `x`). -/
def coverRE (C : Res → ℚ) (x : RE) : ℚ := if x.e = St.x then C x.r else 0

/-- **The model bucket kernel in recursion form**: sum over the joint outcomes of the cover and the `q` helpers
(helper `i` starts in status `s0 i`, win law `patW`, rows `R i`). -/
def modelBucket {q : ℕ} (Rd : Finset (Fin 4)) (F : (Fin q → St) → ℚ) (C : Res → ℚ)
    (Rw : Fin q → Pat → Rows) (patW : Pat → ℚ) (s0 : Fin q → St) : ℚ :=
  ∑ f : Option (Fin q) → RE,
    (∏ o, (Option.elim o (coverRE C) (fun i x => ∑ pat, patW pat * modelJ (Rw i pat) pat (s0 i) emptyRes x)) (f o)) *
      Gfun Rd F f

#print axioms bucket_dom
#print axioms mix_dom
end
end OrderedChain
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
