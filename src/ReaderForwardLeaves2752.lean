import ReaderMeasureRep2752
import Uniform2752ReaderPartialAssembly2752
import R3uCalls2752

/-! # Forward pre-selector leaf law and `TagInputs` (N1 / Risk #4)

Provides:
* `refine_mass` and `refine_mass_sigma`: exact telescoping of a conditional rational
  decoration kernel over any finite leaf tree (`1.1.1.11.1–3`).
* `refineLeaves` and `refineLeavesSigma`: leaf-tree refinement preserving `Leaves.mass`
  and `Leaves.Represents`.
* `forwardLeavesOf` / `forwardLeaves` and `forwardLeaves_rep`: exact representation of
  `avgKeys nu (Experiment.original D)` via `TagLaw.represents` (`ReaderMeasureRep2752`).
* `tagInputsOf` and `tagInputs2752`: populates `TagInputs D Ut Us Ub Uo`
  (`Uniform2752ReaderPartialAssembly2752`), discharging `T`, `rep`, `hu`, and `full` (`4.1`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 220000
set_option exponentiation.threshold 550

namespace Uniform2752.Reader.ForwardLeaves
open Finset ShrincsGolf
open Alias29.Shortage (Ans)
open Alias29.U2754.Images (RawTable unpackCoefficients)
open Short2755.Primary.RootGame.Alias29.External (Experiment)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log (TagInputs)
open Uniform2752.Reuse.Mask
  (avgKeys nu productFail layoutDeep upperHiTop upperHiSuffix upperHiBranch UpperRow OwnerRow
   L2752 W2752)
open Uniform2752.Reuse.Mask.LogRows (Calls)
open Uniform2752.Reader.Prep (Draw Block Leaves Root TagLaw)
open scoped Classical ENNReal
attribute [local irreducible] unpackCoefficients
noncomputable section

/-! ## 1. Rational refinement telescoping (`refine_mass`) -/

/-- Exact telescoping of a finite conditional rational kernel `p a b` summing to `1` over
a finite leaf weight `w a`. -/
theorem refine_mass {A B K : Type} [Fintype A] [Fintype B] [DecidableEq K]
    (w : A → ℚ) (p : A → B → ℚ) (key : A → K)
    (total : ∀ a, ∑ b, p a b = 1) (k : K) :
    (∑ a, ∑ b, if key a = k then w a * p a b else 0) =
      ∑ a, if key a = k then w a else 0 := by
  refine sum_congr rfl fun a _ => ?_
  by_cases h : key a = k
  · simp [h, ← mul_sum, total a]
  · simp [h]

/-- Dependent-fibre version of `refine_mass`. -/
theorem refine_mass_sigma {A K : Type} [Fintype A] [DecidableEq K]
    (B : A → Type) [∀ a, Fintype (B a)]
    (w : A → ℚ) (p : ∀ a, B a → ℚ) (key : A → K)
    (total : ∀ a, ∑ b : B a, p a b = 1) (k : K) :
    (∑ x : Σ a, B a, if key x.1 = k then w x.1 * p x.1 x.2 else 0) =
      ∑ a, if key a = k then w a else 0 := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : key a = k
  · simp [h, ← mul_sum, total a]
  · simp [h]

/-- Refine a `Leaves K A` by a conditional rational kernel `p : A → B → ℚ`. -/
def refineLeaves {A B K : Type} [Fintype A] [Fintype B]
    (L : Leaves K A) (p : A → B → ℚ) (p_nn : ∀ a b, 0 ≤ p a b) : Leaves K (A × B) where
  p z := L.p z.1 * p z.1 z.2
  p_nn z := mul_nonneg (L.p_nn z.1) (p_nn z.1 z.2)
  key z := L.key z.1

theorem refineLeaves_mass {A B K : Type} [Fintype A] [Fintype B] [DecidableEq K]
    (L : Leaves K A) (p : A → B → ℚ) (p_nn : ∀ a b, 0 ≤ p a b)
    (total : ∀ a, ∑ b, p a b = 1) (k : K) :
    (refineLeaves L p p_nn).mass k = L.mass k := by
  simp only [Leaves.mass, refineLeaves, sum_filter]
  rw [Fintype.sum_prod_type]
  exact refine_mass L.p p L.key total k

theorem refineLeaves_rep {A B K : Type} [Fintype A] [Fintype B] [DecidableEq K]
    {lam : OracleComp.ProbComp K} (L : Leaves K A) (hrep : L.Represents lam)
    (p : A → B → ℚ) (p_nn : ∀ a b, 0 ≤ p a b) (total : ∀ a, ∑ b, p a b = 1) :
    (refineLeaves L p p_nn).Represents lam := by
  intro k
  rw [refineLeaves_mass L p p_nn total k]
  exact hrep k

/-- Refine a `Leaves K A` by a dependent conditional rational kernel `p : ∀ a, B a → ℚ`. -/
def refineLeavesSigma {A K : Type} [Fintype A]
    (B : A → Type) [∀ a, Fintype (B a)]
    (L : Leaves K A) (p : ∀ a, B a → ℚ) (p_nn : ∀ a b, 0 ≤ p a b) :
    Leaves K (Σ a, B a) where
  p z := L.p z.1 * p z.1 z.2
  p_nn z := mul_nonneg (L.p_nn z.1) (p_nn z.1 z.2)
  key z := L.key z.1

theorem refineLeavesSigma_mass {A K : Type} [Fintype A] [DecidableEq K]
    (B : A → Type) [∀ a, Fintype (B a)]
    (L : Leaves K A) (p : ∀ a, B a → ℚ) (p_nn : ∀ a b, 0 ≤ p a b)
    (total : ∀ a, ∑ b : B a, p a b = 1) (k : K) :
    (refineLeavesSigma B L p p_nn).mass k = L.mass k := by
  simp only [Leaves.mass, refineLeavesSigma, sum_filter]
  exact refine_mass_sigma B L.p p L.key total k

theorem refineLeavesSigma_rep {A K : Type} [Fintype A] [DecidableEq K]
    (B : A → Type) [∀ a, Fintype (B a)]
    {lam : OracleComp.ProbComp K} (L : Leaves K A) (hrep : L.Represents lam)
    (p : ∀ a, B a → ℚ) (p_nn : ∀ a b, 0 ≤ p a b) (total : ∀ a, ∑ b : B a, p a b = 1) :
    (refineLeavesSigma B L p p_nn).Represents lam := by
  intro k
  rw [refineLeavesSigma_mass B L p p_nn total k]
  exact hrep k

/-! ## 2. Forward pre-selector leaf law (`forwardLeaves`, `forwardLeaves_rep`) -/

/-- Degenerate one-point positive draw. -/
def unitDraw : Draw where
  I := Unit
  wt _ := 1
  pos _ := zero_lt_one
  total := by simp

/-- Parametric forward leaf law for any auxiliary coin `coin` and block tree `tree`. -/
def forwardLeavesOf (D : Finset Query) (coin : Draw)
    (tree : RawTable × SecretKey → coin.I → Block (D → Ans)) :
    Σ (Z : Type) (_ : Fintype Z), Leaves (RawTable × Experiment.Seed D) Z :=
  ⟨Root.Leaf coin tree, inferInstance, TagLaw.leaves D coin tree⟩

theorem forwardLeavesOf_rep (D : Finset Query) (coin : Draw)
    (tree : RawTable × SecretKey → coin.I → Block (D → Ans)) :
    (forwardLeavesOf D coin tree).2.2.Represents (avgKeys nu (Experiment.original D)) :=
  TagLaw.represents D coin tree

theorem forwardLeavesOf_pos (D : Finset Query) (coin : Draw)
    (tree : RawTable × SecretKey → coin.I → Block (D → Ans))
    (z : (forwardLeavesOf D coin tree).1) :
    0 < (forwardLeavesOf D coin tree).2.2.p z :=
  Root.positive unpackCoefficients coin tree z

/-- Concrete forward pre-selector leaf law for `(D, hb, C)`. -/
def forwardLeaves (D : Finset Query) (_hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (_C : Calls D) :
    Σ (Z : Type) (_ : Fintype Z), Leaves (RawTable × Experiment.Seed D) Z :=
  forwardLeavesOf D unitDraw (fun _ _ => Block.finish (D → Ans))

theorem forwardLeaves_rep (D : Finset Query) (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (C : Calls D) :
    (forwardLeaves D hb C).2.2.Represents (avgKeys nu (Experiment.original D)) :=
  forwardLeavesOf_rep D unitDraw (fun _ _ => Block.finish (D → Ans))

theorem forwardLeaves_pos (D : Finset Query) (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (C : Calls D)
    (z : (forwardLeaves D hb C).1) :
    0 < (forwardLeaves D hb C).2.2.p z :=
  forwardLeavesOf_pos D unitDraw (fun _ _ => Block.finish (D → Ans)) z

/-! ## 3. `TagInputs` assembly (`tagInputsOf`, `tagInputs2752`) -/

section TagInputsSection
variable (D : Finset Query)
  (Ut : RawTable → SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
  (Us : RawTable → SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
  (Ub : RawTable → SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
  (Uo : RawTable → SecretKey → OwnerRow (layoutDeep D))

/-- Construct `TagInputs` from any `(coin, tree)` forward leaf law and selector `sel`. -/
def tagInputsOf (coin : Draw) (tree : RawTable × SecretKey → coin.I → Block (D → Ans))
    (sel : (TagLaw.leaves D coin tree).LiveLeaf
      (fun k => Alias29.Shortage.usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k)) → Draw) :
    TagInputs D Ut Us Ub Uo where
  Z := Root.Leaf coin tree
  L := TagLaw.leaves D coin tree
  sel := sel
  rep := TagLaw.represents D coin tree

/-- Construct `TagInputs` directly from `forwardLeaves D hb C` and any selector `sel`. -/
def tagInputs2752 (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (C : Calls D)
    (sel : (forwardLeaves D hb C).2.2.LiveLeaf
      (fun k => Alias29.Shortage.usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k)) → Draw) :
    TagInputs D Ut Us Ub Uo :=
  tagInputsOf D Ut Us Ub Uo unitDraw (fun _ _ => Block.finish (D → Ans)) sel

/-- Inhabited `TagInputs` instance using the trivial one-point selector `unitDraw`. -/
def tagInputs2752_unit (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (C : Calls D) :
    TagInputs D Ut Us Ub Uo :=
  tagInputs2752 D Ut Us Ub Uo hb C (fun _ => unitDraw)

end TagInputsSection

#print axioms refine_mass
#print axioms refine_mass_sigma
#print axioms refineLeaves_mass
#print axioms refineLeaves_rep
#print axioms refineLeavesSigma_mass
#print axioms refineLeavesSigma_rep
#print axioms forwardLeavesOf_rep
#print axioms forwardLeavesOf_pos
#print axioms forwardLeaves_rep
#print axioms forwardLeaves_pos
#print axioms tagInputsOf
#print axioms tagInputs2752
#print axioms tagInputs2752_unit

end
end Uniform2752.Reader.ForwardLeaves
