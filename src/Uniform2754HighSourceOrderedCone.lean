import Uniform2754HighSourceOrderedCover
/-!
The multi-helper cone, charged additively (amine-s1).  DRAFT, UNTESTED (not built).  No `sorry`.

`Res` stays the Direct bits.  The true value is split into the Direct part and the part that is Valid only through the cone of two or more helpers:
  `trueValue ≤ directValue + kappaBlock * Fmax`.
* `ConeSplit` (Event-level hypothesis structure) : `direct` is the `BucketLaw` of the Direct event (its probability is `directValue`), `add` is the additive inequality.
* `blockDominanceCone` : `trueValue ≤ kerEval … + kappaBlock * Fmax`, from `blockDominance` for the Direct part.  `ConeSplitD` / `blockDominanceConeD` : the same with the cover only dominated (`BucketLawD`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace OrderedChain
open Finset
noncomputable section

/-- The additive split: the Direct event's bucket law, and the cone charge. -/
structure ConeSplit {q : ℕ} (Rd : Finset (Fin 4)) (F : (Fin q → St) → ℚ) (C : Res → ℚ)
    (trueValue directValue kappaBlock Fmax : ℚ) (trueLaw : Option (Fin q) → RE → ℚ) : Prop where
  direct : BucketLaw Rd F C directValue trueLaw
  add : trueValue ≤ directValue + kappaBlock * Fmax

/-- The additive split with the cover only dominated. -/
structure ConeSplitD {q : ℕ} (Rd : Finset (Fin 4)) (F : (Fin q → St) → ℚ) (C : Res → ℚ)
    (trueValue directValue kappaBlock Fmax : ℚ) (trueLaw : Option (Fin q) → RE → ℚ) : Prop where
  direct : BucketLawD Rd F C directValue trueLaw
  add : trueValue ≤ directValue + kappaBlock * Fmax

/-- **Block dominance with the cone charge.** -/
theorem blockDominanceCone {q : ℕ} (Rd : Finset (Fin 4)) (F : (Fin q → St) → ℚ) (F' : ℕ → ℚ)
    (hF : ∀ e, F e = F' (countC e)) (hF0 : ∀ e, 0 ≤ F e) (C : Res → ℚ) (hC : ∀ r, 0 ≤ C r)
    (Rw : Fin q → Pat → Rows) (patW : Pat → ℚ) (hp : ∀ x, 0 ≤ patW x) (s0 : Fin q → St)
    (trueValue directValue kappaBlock Fmax : ℚ) (trueLaw : Option (Fin q) → RE → ℚ)
    (H : Fin q → Pat → Type) [∀ i pat, Fintype (H i pat)]
    (h1 : ConeSplit Rd F C trueValue directValue kappaBlock Fmax trueLaw)
    (h2 : HelperBounds Rw patW s0 trueLaw H) :
    trueValue ≤ kerEval (q := q) Rd F' C (Lh Rw patW s0) + kappaBlock * Fmax := by
  have hd := blockDominance Rd F F' hF hF0 C hC Rw patW hp s0 directValue trueLaw H h1.direct h2
  have ha := h1.add
  linarith

/-- The same with a dominated cover. -/
theorem blockDominanceConeD {q : ℕ} (Rd : Finset (Fin 4)) (F : (Fin q → St) → ℚ) (F' : ℕ → ℚ)
    (hF : ∀ e, F e = F' (countC e)) (hF0 : ∀ e, 0 ≤ F e) (C : Res → ℚ) (hC : ∀ r, 0 ≤ C r)
    (Rw : Fin q → Pat → Rows) (patW : Pat → ℚ) (hp : ∀ x, 0 ≤ patW x) (s0 : Fin q → St)
    (trueValue directValue kappaBlock Fmax : ℚ) (trueLaw : Option (Fin q) → RE → ℚ)
    (H : Fin q → Pat → Type) [∀ i pat, Fintype (H i pat)]
    (h1 : ConeSplitD Rd F C trueValue directValue kappaBlock Fmax trueLaw)
    (h2 : HelperBounds Rw patW s0 trueLaw H) :
    trueValue ≤ kerEval (q := q) Rd F' C (Lh Rw patW s0) + kappaBlock * Fmax := by
  have hd := blockDominanceD Rd F F' hF hF0 C hC Rw patW hp s0 directValue trueLaw H h1.direct h2
  have ha := h1.add
  linarith

#print axioms blockDominanceCone
#print axioms blockDominanceConeD
end
end OrderedChain
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
