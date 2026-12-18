import Uniform2754HighSourceOrderedPin
import Uniform2754HighSourceOrderedCover
/-!
Assembly with the cone pins (amine-s1).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive.

* `BucketLawP` : (H1) with the cone: the true bucket probability is `∑_f (∏_o trueLaw o (f o)) * GfunP Rd pd F f`, the cover law only dominated (`CoverBounds`), nonnegative.
  The day set `pd l` of a pin label `l` is the Event-level pin pattern (a pin serving one day, or two consecutive days).
* `blockDominanceP` : the true bucket probability is at most `kerEvalP Rd pd F' C (Lh Rw patW s0)`.  `HelperBounds` is unchanged (its `TrueStepBounds` now carries the pin rows).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace OrderedChain
open Finset
noncomputable section

/-- (H1, with the cone) The true bucket probability as a sum over joint outcomes of independent laws. -/
structure BucketLawP {q : ℕ} (Rd : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4)) (F : (Fin q → St) → ℚ)
    (C : Res → ℚ) (P : ℚ) (trueLaw : Option (Fin q) → RE → ℚ) : Prop where
  eq : P = ∑ f : Option (Fin q) → RE, (∏ o, trueLaw o (f o)) * GfunP Rd pd F f
  cover : CoverBounds C (trueLaw none)
  nonneg : ∀ o x, 0 ≤ trueLaw o x

/-- **Block dominance with the cone.** -/
theorem blockDominanceP {q : ℕ} (Rd : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4))
    (F : (Fin q → St) → ℚ) (F' : ℕ → ℚ)
    (hF : ∀ e, F e = F' (countC e)) (hF0 : ∀ e, 0 ≤ F e) (C : Res → ℚ) (hC : ∀ r, 0 ≤ C r)
    (Rw : Fin q → Pat → Rows) (patW : Pat → ℚ) (hp : ∀ x, 0 ≤ patW x) (s0 : Fin q → St)
    (P : ℚ) (trueLaw : Option (Fin q) → RE → ℚ) (H : Fin q → Pat → Type) [∀ i pat, Fintype (H i pat)]
    (h1 : BucketLawP Rd pd F C P trueLaw) (h2 : HelperBounds Rw patW s0 trueLaw H) :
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
    | some i =>
      have hm := mix_dom (H := fun pat => H i pat) (fun pat => h2.st i pat) (fun pat => Rw i pat)
        (fun pat => h2.good i pat) (fun pat => h2.bounds i pat) (fun pat => h2.h0 i pat) patW hp
        (s0 i) emptyRes (fun pat => h2.stat0 i pat) (fun pat => h2.pre0 i pat)
      have hl : trueLaw (some i) = fun x => ∑ pat, patW pat * trueJ (h2.st i pat) (h2.h0 i pat) x :=
        funext fun x => h2.law i x
      rw [hl]
      exact hm
  have hbd := bucketP_dom Rd pd F hF0 trueLaw ν h1.nonneg hν hd
  have hmb : modelBucketP Rd pd F C Rw patW s0 =
      ∑ f : Option (Fin q) → RE, (∏ o, ν o (f o)) * GfunP Rd pd F f := rfl
  calc P = ∑ f : Option (Fin q) → RE, (∏ o, trueLaw o (f o)) * GfunP Rd pd F f := h1.eq
    _ ≤ ∑ f : Option (Fin q) → RE, (∏ o, ν o (f o)) * GfunP Rd pd F f := hbd
    _ = modelBucketP Rd pd F C Rw patW s0 := hmb.symm
    _ = kerEvalP (q := q) Rd pd F' C (Lh Rw patW s0) := modelBucketP_collapse Rd pd F F' hF C Rw patW s0

#print axioms blockDominanceP
end
end OrderedChain
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
