import Uniform2754HighSourceOrderedAssembly
/-!
The cover side of the assembly (amine-s1), C3 part 1.  DRAFT, UNTESTED (not built).  No `sorry`.

* `CoverBounds C trueCover` : the cover's true law on `RE` (index `none` of the bucket law) is nonnegative and dominated by the evaluator's cover law `coverRE C` (up-set mass domination).
* `BucketLawD` : `BucketLaw` with the cover equality weakened to `CoverBounds`; `BucketLaw.toD` shows the old structure is the special case.
* `blockDominanceD` : `blockDominance` under `BucketLawD` (`bucket_dom` already takes per-index `Dominates`).
The Catalan count `kapValid` (the cover's true law at depth ≥ 2, the Valid-tree count) comes next, with the lemma that its mass is at most `coverRE C`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace OrderedChain
open Finset
noncomputable section

/-- (C3) The cover's true law is nonnegative and dominated by the evaluator's cover law. -/
structure CoverBounds (C : Res → ℚ) (trueCover : RE → ℚ) : Prop where
  dom : Dominates trueCover (coverRE C)
  nonneg : ∀ x, 0 ≤ trueCover x

/-- (H1, weakened) The true bucket probability, with the cover only dominated. -/
structure BucketLawD {q : ℕ} (Rd : Finset (Fin 4)) (F : (Fin q → St) → ℚ) (C : Res → ℚ)
    (P : ℚ) (trueLaw : Option (Fin q) → RE → ℚ) : Prop where
  eq : P = ∑ f : Option (Fin q) → RE, (∏ o, trueLaw o (f o)) * Gfun Rd F f
  cover : CoverBounds C (trueLaw none)
  nonneg : ∀ o x, 0 ≤ trueLaw o x

theorem BucketLaw.toD {q : ℕ} {Rd : Finset (Fin 4)} {F : (Fin q → St) → ℚ} {C : Res → ℚ} {P : ℚ}
    {trueLaw : Option (Fin q) → RE → ℚ} (h : BucketLaw Rd F C P trueLaw) : BucketLawD Rd F C P trueLaw where
  eq := h.eq
  cover := ⟨fun U _ => le_of_eq (Finset.sum_congr rfl fun x _ => h.cover x), h.nonneg none⟩
  nonneg := h.nonneg

/-- **Block dominance with a dominated cover.** -/
theorem blockDominanceD {q : ℕ} (Rd : Finset (Fin 4)) (F : (Fin q → St) → ℚ) (F' : ℕ → ℚ)
    (hF : ∀ e, F e = F' (countC e)) (hF0 : ∀ e, 0 ≤ F e) (C : Res → ℚ) (hC : ∀ r, 0 ≤ C r)
    (Rw : Fin q → Pat → Rows) (patW : Pat → ℚ) (hp : ∀ x, 0 ≤ patW x) (s0 : Fin q → St)
    (P : ℚ) (trueLaw : Option (Fin q) → RE → ℚ) (H : Fin q → Pat → Type) [∀ i pat, Fintype (H i pat)]
    (h1 : BucketLawD Rd F C P trueLaw) (h2 : HelperBounds Rw patW s0 trueLaw H) :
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
    | none => exact h1.cover.dom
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

#print axioms blockDominanceD
end
end OrderedChain
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
