import Uniform2754HighSourceOrderedCollapse
/-!
Assembly: the block dominance theorem (amine-s1).  DRAFT, UNTESTED (not built).  No `sorry`.

The two Event-level pieces are hypothesis structures, to be instantiated from the Event library:
* `BucketLaw` (H1): the true bucket probability equals `∑_f (∏_o trueLaw o (f o)) * Gfun Rd F f`, with `trueLaw none` the cover's law (`coverRE C`) and `trueLaw (some i)` the helper's joint law
  of (resolution vector, end status); nonnegative.
* `HelperBounds` (H2): for each helper `i` and each win pattern, a `TrueStep` with `TrueStepBounds (Rw i pat) pat` started at `(s0 i, emptyRes)`, whose joint law mixed over `patW` is `trueLaw (some i)`.

`blockDominance` : the true bucket probability is at most `kerEval Rd F' C (Lh Rw patW s0)`, the evaluator's kernel.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace OrderedChain
open Finset
noncomputable section

/-- (H1) The true bucket probability `P` as a sum over joint outcomes of independent laws. -/
structure BucketLaw {q : ℕ} (Rd : Finset (Fin 4)) (F : (Fin q → St) → ℚ) (C : Res → ℚ)
    (P : ℚ) (trueLaw : Option (Fin q) → RE → ℚ) : Prop where
  eq : P = ∑ f : Option (Fin q) → RE, (∏ o, trueLaw o (f o)) * Gfun Rd F f
  cover : ∀ x, trueLaw none x = coverRE C x
  nonneg : ∀ o x, 0 ≤ trueLaw o x

/-- (H2) Each helper's true law is a pattern mixture of true steps satisfying the row bounds. -/
structure HelperBounds {q : ℕ} (Rw : Fin q → Pat → Rows) (patW : Pat → ℚ) (s0 : Fin q → St)
    (trueLaw : Option (Fin q) → RE → ℚ) (H : Fin q → Pat → Type) [∀ i pat, Fintype (H i pat)] where
  st : ∀ i pat, TrueStep (H i pat)
  good : ∀ i pat, (Rw i pat).Good
  bounds : ∀ i pat, TrueStepBounds (st i pat) (Rw i pat) pat
  h0 : ∀ i pat, H i pat
  stat0 : ∀ i pat, (st i pat).stat (h0 i pat) = s0 i
  pre0 : ∀ i pat, (st i pat).pre (h0 i pat) = emptyRes
  law : ∀ i x, trueLaw (some i) x = ∑ pat, patW pat * trueJ (st i pat) (h0 i pat) x

theorem coverRE_nonneg (C : Res → ℚ) (hC : ∀ r, 0 ≤ C r) (x : RE) : 0 ≤ coverRE C x := by
  unfold coverRE
  split_ifs
  · exact hC _
  · exact le_rfl

theorem modelJ_nonneg {R : Rows} (hR : R.Good) (pat : Pat) (s : St) (p : Res) (x : RE) :
    0 ≤ modelJ R pat s p x := by
  unfold modelJ
  exact vrec_nonneg hR pat (ptInd x) (fun p s => by unfold ptInd; split_ifs <;> norm_num) _ _ _ _

/-- **Block dominance.**  The true bucket probability is at most the evaluator's census kernel. -/
theorem blockDominance {q : ℕ} (Rd : Finset (Fin 4)) (F : (Fin q → St) → ℚ) (F' : ℕ → ℚ)
    (hF : ∀ e, F e = F' (countC e)) (hF0 : ∀ e, 0 ≤ F e) (C : Res → ℚ) (hC : ∀ r, 0 ≤ C r)
    (Rw : Fin q → Pat → Rows) (patW : Pat → ℚ) (hp : ∀ x, 0 ≤ patW x) (s0 : Fin q → St)
    (P : ℚ) (trueLaw : Option (Fin q) → RE → ℚ) (H : Fin q → Pat → Type) [∀ i pat, Fintype (H i pat)]
    (h1 : BucketLaw Rd F C P trueLaw) (h2 : HelperBounds Rw patW s0 trueLaw H) :
    P ≤ kerEval (q := q) Rd F' C (Lh Rw patW s0) := by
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
    | none =>
      intro U hU
      exact le_of_eq (Finset.sum_congr rfl fun x _ => h1.cover x)
    | some i =>
      have hm := mix_dom (H := fun pat => H i pat) (fun pat => h2.st i pat) (fun pat => Rw i pat)
        (fun pat => h2.good i pat) (fun pat => h2.bounds i pat) (fun pat => h2.h0 i pat) patW hp
        (s0 i) emptyRes (fun pat => h2.stat0 i pat) (fun pat => h2.pre0 i pat)
      have hl : trueLaw (some i) = fun x => ∑ pat, patW pat * trueJ (h2.st i pat) (h2.h0 i pat) x :=
        funext fun x => h2.law i x
      rw [hl]
      exact hm
  have hbd := bucket_dom Rd F hF0 trueLaw ν h1.nonneg hν hd
  have hmb : modelBucket Rd F C Rw patW s0 =
      ∑ f : Option (Fin q) → RE, (∏ o, ν o (f o)) * Gfun Rd F f := rfl
  calc P = ∑ f : Option (Fin q) → RE, (∏ o, trueLaw o (f o)) * Gfun Rd F f := h1.eq
    _ ≤ ∑ f : Option (Fin q) → RE, (∏ o, ν o (f o)) * Gfun Rd F f := hbd
    _ = modelBucket Rd F C Rw patW s0 := hmb.symm
    _ = kerEval (q := q) Rd F' C (Lh Rw patW s0) := modelBucket_collapse Rd F F' hF C Rw patW s0

#print axioms blockDominance
end
end OrderedChain
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
