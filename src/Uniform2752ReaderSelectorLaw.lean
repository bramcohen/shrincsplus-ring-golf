import Uniform2752ReaderFiber
import Uniform2754StatusKeyed

/-! The full selector law of ReaderPreparation2752 §2. Its argument
is a decoder fixed before the selector is sampled. -/
namespace Uniform2752.Reader.Prep
open Short2755.Primary.RootGame.Alias29.External.Projection
open Short2755.Primary.RateAudit OracleComp OracleSpec OracleComp.EvalDist
open Uniform2754.Compiler.Tape.Outer.Joint.Services.StatusClasses
open _root_.Alias29.U2754.Digest (Answer)
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

private theorem table_law {A B I : Type} [Fintype A] [DecidableEq B] [SampleableType A]
    [Inhabited A] [Fintype I] [DecidableEq I] (f : A → B) (g : I → B) :
    ∃ l : Law (I → A), ∀ x, Pr[= x | tab (fun i => unifFiber f (g i))] =
      ENNReal.ofReal (l.wt x : ℝ) := by
  refine rational_law _ fun x => ?_
  choose t nn eq using fun i => fiber_atom f (g i) (x i)
  refine ⟨∏ i, t i, Finset.prod_nonneg (fun i _ => nn i), ?_⟩
  rw [probOutput_tab, Rat.cast_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => Rat.cast_nonneg.mpr (nn i))]
  exact Finset.prod_congr rfl fun i _ => eq i

variable (dec : BitVec 256 → Option Answer)

theorem selector_exists :
    ∃ l : Law FibTab, ∀ x, Pr[= x | SF dec] = ENNReal.ofReal (l.wt x : ℝ) := by
  unfold SF
  exact table_law dec (fun i : (Short2755.Primary.RootGame.Counter92.Salt × ShrincsGolf.Message) × Option Answer => i.2)

def selectorLaw : Law FibTab := (selector_exists dec).choose

theorem selector_prob (x : FibTab) :
    Pr[= x | SF dec] = ENNReal.ofReal ((selectorLaw dec).wt x : ℝ) :=
  (selector_exists dec).choose_spec x

end
end Uniform2752.Reader.Prep
