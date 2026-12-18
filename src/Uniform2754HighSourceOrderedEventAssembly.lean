import Uniform2754HighSourceOrderedEventProcess
/-!
The end-to-end assembly (amine-s1).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive: nothing accepted changes.

* `HelperBoundsD` : the dominance form of (H2).  Each helper's true law (a nonnegative function of the outcome `RE`) is dominated by the pattern mixture of the model laws.  Replaces `HelperBounds.law` for the Event
  instance (the iterated coarse kernel does not give the true law of a history process; see `EventProcess`).
* `blockDominancePD` : `blockDominanceP` with `HelperBoundsD`.  The bucket law `BucketLawP` is unchanged: `bucket_factor` must give the bucket probability as `∑_f (∏_o trueLaw o (f o)) * GfunP Rd pd F f`,
  a mixture of products of the individual helper laws, with `trueLaw o` nonnegative, `trueLaw none` bounded by `CoverBounds`.
* `mix_dom_unnorm` : dominance of a normalised pattern mixture from the pattern-wise dominance of the unnormalised true laws.
* `eventHelperDom` : the Event instance: patterns `W_pat = Hi ∧ patOf = pat`, the process of each pattern a `CondData` (`bData`, `compData`, any start status), and the helper law
  `(∑_pat ∑_h M_4^pat(h) * ptInd x ...) / P(Hi)`, which is `P(Hi, outRE = x) / P(Hi)`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace OrderedChain
open Finset
noncomputable section

/-- (H2, dominance form) Each helper's true law is dominated by the pattern mixture of the model laws. -/
structure HelperBoundsD {q : ℕ} (Rw : Fin q → Pat → Rows) (patW : Pat → ℚ) (s0 : Fin q → St)
    (trueLaw : Option (Fin q) → RE → ℚ) : Prop where
  good : ∀ i pat, (Rw i pat).Good
  dom : ∀ i, Dominates (trueLaw (some i))
    (fun x => ∑ pat, patW pat * modelJ (Rw i pat) pat (s0 i) emptyRes x)

/-- **Block dominance with the cone, dominance form.** -/
theorem blockDominancePD {q : ℕ} (Rd : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4))
    (F : (Fin q → St) → ℚ) (F' : ℕ → ℚ)
    (hF : ∀ e, F e = F' (countC e)) (hF0 : ∀ e, 0 ≤ F e) (C : Res → ℚ) (hC : ∀ r, 0 ≤ C r)
    (Rw : Fin q → Pat → Rows) (patW : Pat → ℚ) (hp : ∀ x, 0 ≤ patW x) (s0 : Fin q → St)
    (P : ℚ) (trueLaw : Option (Fin q) → RE → ℚ)
    (h1 : BucketLawP Rd pd F C P trueLaw) (h2 : HelperBoundsD Rw patW s0 trueLaw) :
    P ≤ kerEvalP (q := q) Rd pd F' C (Lh Rw patW s0) := by
  let ν : Option (Fin q) → RE → ℚ := fun o =>
    Option.elim o (coverRE C) (fun i x => ∑ pat, patW pat * modelJ (Rw i pat) pat (s0 i) emptyRes x)
  have hν : ∀ o x, 0 ≤ ν o x := by
    intro o x
    cases o with
    | none => exact coverRE_nonneg C hC x
    | some i =>
      exact Finset.sum_nonneg fun pat _ => mul_nonneg (hp pat) (modelJ_nonneg (h2.good i pat) pat _ _ x)
  have hd : ∀ o, Dominates (trueLaw o) (ν o) := by
    intro o
    cases o with
    | none => exact h1.cover.dom
    | some i => exact h2.dom i
  have hbd := bucketP_dom Rd pd F hF0 trueLaw ν h1.nonneg hν hd
  have hmb : modelBucketP Rd pd F C Rw patW s0 =
      ∑ f : Option (Fin q) → RE, (∏ o, ν o (f o)) * GfunP Rd pd F f := rfl
  calc P = ∑ f : Option (Fin q) → RE, (∏ o, trueLaw o (f o)) * GfunP Rd pd F f := h1.eq
    _ ≤ ∑ f : Option (Fin q) → RE, (∏ o, ν o (f o)) * GfunP Rd pd F f := hbd
    _ = modelBucketP Rd pd F C Rw patW s0 := hmb.symm
    _ = kerEvalP (q := q) Rd pd F' C (Lh Rw patW s0) := modelBucketP_collapse Rd pd F F' hF C Rw patW s0

/-- A normalised pattern mixture is dominated when each unnormalised pattern law is dominated by its weight times the model. -/
theorem mix_dom_unnorm {α κ : Type} [Fintype α] [Preorder α] [Fintype κ] (Pn : ℚ) (hPn : 0 < Pn)
    (w : κ → ℚ) (μ ν : κ → α → ℚ) (hd : ∀ k, Dominates (μ k) (fun x => w k * ν k x)) :
    Dominates (fun x => (∑ k, μ k x) / Pn) (fun x => ∑ k, (w k / Pn) * ν k x) := by
  intro U hU
  have e2 : ∑ x ∈ U, ∑ k, (w k / Pn) * ν k x = (∑ x ∈ U, ∑ k, w k * ν k x) / Pn := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  calc ∑ x ∈ U, (∑ k, μ k x) / Pn = (∑ k, ∑ x ∈ U, μ k x) / Pn := by
        rw [← Finset.sum_div, Finset.sum_comm]
    _ ≤ (∑ k, ∑ x ∈ U, w k * ν k x) / Pn :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => hd k U hU) hPn.le
    _ = ∑ x ∈ U, ∑ k, (w k / Pn) * ν k x := by
        rw [e2, Finset.sum_comm]

#print axioms blockDominancePD
#print axioms mix_dom_unnorm
end
end OrderedChain

namespace EventObl
open Contacts Batch Finset OrderedChain
noncomputable section

/-- **The Event helper law, dominated.**  `Hi` splits into the patterns `patOf = pat`; the process of each pattern is a conditional history process with the row bounds of that pattern.  The helper law
`(∑_pat ∑_h M_4^pat(h) ptInd x ...) / P(Hi)` is dominated by the mixture of the model laws with weights `P(Hi, pat) / P(Hi)`. -/
theorem eventHelperDom {A : Type} [Fintype A] {H : Pat → Type} [∀ pat, Fintype (H pat)]
    [∀ pat, DecidableEq (H pat)] (Hi : A → Prop) (D : ∀ pat, CondData A (H pat))
    (Rw : Pat → Rows) (hR : ∀ pat, (Rw pat).Good)
    (hb : ∀ pat, TrueStepBounds (D pat).step (Rw pat) pat)
    (h0 : ∀ pat, H pat) (s0 : St) (hs : ∀ pat, (D pat).stat (h0 pat) = s0)
    (hpre : ∀ pat, (D pat).pre (h0 pat) = emptyRes)
    (h0W : ∀ pat y, (D pat).W y → (D pat).hist 0 y = h0 pat)
    (hPos : 0 < probability Hi) :
    Dominates
      (fun x : RE => (∑ pat, ∑ h, (D pat).M 4 h * ptInd x ((D pat).pre h) ((D pat).stat h)) / probability Hi)
      (fun x : RE => ∑ pat, (probability (D pat).W / probability Hi) * modelJ (Rw pat) pat s0 emptyRes x) := by
  refine mix_dom_unnorm (probability Hi) hPos (fun pat => probability (D pat).W)
    (fun pat x => ∑ h, (D pat).M 4 h * ptInd x ((D pat).pre h) ((D pat).stat h))
    (fun pat x => modelJ (Rw pat) pat s0 emptyRes x) fun pat => ?_
  have := (D pat).proc_dom (hR pat) (hb pat) (h0 pat) (h0W pat)
  rw [hs pat, hpre pat] at this
  exact this

#print axioms eventHelperDom
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
