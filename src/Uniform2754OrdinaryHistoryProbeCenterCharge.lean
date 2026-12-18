import Uniform2754OrdinaryHistoryProbeCenterProduct
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Center
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable {N I : Type} [Fintype N] [DecidableEq N] [Fintype J]
  (v : J → ℚ) (r : Ranks J) (S : Finset Probe)
  (c : N → PhysicalRanks.Column) (j : N → J)

def left (w : Path) (a : N → Path) :=
  S \ univ.biUnion (fun i => fired r S w (a i) (c i) (j i))
def rest (w : Path) (b : N → Word) :=
  S \ univ.biUnion (fun i => bright r S w (b i) (c i) (j i))

theorem reduce (C : N → Row p w) {x : N → X} (h : x ∈ pool C) :
    left r S c j w (p ∘ x) = rest r S c j w (words p x) := by
  unfold left rest
  congr 1
  apply biUnion_congr rfl
  intro i _
  exact brightEq r S ((C i).center _ (Fintype.mem_piFinset.mp h i))

theorem realLow (low : ∀ y,0 ≤ v y) (L : List (Blend I p w)) (U : Finset Probe) :
    0 ≤ Blend.realPrice v r S L U := by
  induction L generalizing U with
  | nil => simp only [Blend.realPrice];split <;> norm_num
  | cons a L ih =>
    rw [Blend.realPrice]
    exact sum_nonneg fun i hi => mul_nonneg (a.low i hi) (sum_nonneg fun _ _ =>
      div_nonneg (sum_nonneg fun y _ => mul_nonneg (low y) (ih _)) (by norm_num))

theorem charge (low : ∀ y,0 ≤ v y) (C : N → Row p w) (L : List (Blend I p w)) :
    (∑ x ∈ pool C,Blend.realPrice v r S L (left r S c j w (p ∘ x))) ≤
      ∑ b,total C * Blend.realPrice v r S L (rest r S c j w b) := by
  refine le_trans ?_ (productBound C
    (fun b => Blend.realPrice v r S L (rest r S c j w b)) fun _ => realLow v r S low L _)
  exact le_of_eq (sum_congr rfl fun x hx => congrArg (Blend.realPrice v r S L) (reduce r S c j C hx))

#print axioms charge
end Center
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
