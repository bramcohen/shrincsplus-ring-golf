import Uniform2754TransportBottomDriverLiveSwap
import Uniform2754TransportBottomDriverMiddleReadout
namespace Uniform2754.Compiler.Tape
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A D : Type} {n : ℕ}

variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
    (pg : Raw sz Bool) (g : Gate sz (K × Coord)) (d : Tape n)
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig DigTab Starts frame opening)
open _root_.Alias29.TableRun
variable (c : Channel sz (K × Coord)) (δ : Dig) (r : Starts) (T : DigTab)
open Short2755.Primary.RootGame.Alias29.External.Projection (State)
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal

namespace Mixed
variable {I Y : Type} [Fintype I] (μ : Law I) (p : I → ProbComp Y)
    (samp : ∀ i, Sample (p i))
abbrev Atom := Σ i : I, (samp i).I
def law : Law (Atom p samp) :=
  ⟨fun z => μ.wt z.1 * (samp z.1).law.wt z.2,
   fun z => mul_nonneg (μ.pos _) ((samp z.1).law.pos _),by
     rw [Fintype.sum_sigma]
     simp only [←mul_sum]
     conv_lhs => arg 2; ext i; rw [(samp i).law.unit,mul_one]
     exact μ.unit⟩
def event (z : Atom p samp) := (z.1,(samp z.1).out z.2)
theorem exact_law (f : I × Y → ℝ≥0∞) :
    avg μ (fun i => expectedValue (p i) (fun y => f (i,y))) =
      avg (law μ p samp) (fun z => f (event p samp z)) := by
  unfold avg
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [← (samp i).exact_ev,sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [law,event,Rat.cast_mul,ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (μ.pos i))]
  simp only [mul_assoc,mul_left_comm,mul_comm]
#print axioms exact_law
end Mixed
namespace Mixed
def uniformLaw (n : ℕ) : Law (Fin (n+1)) := ⟨fun _ => ((n:ℚ)+1)⁻¹,fun _ => by positivity,by
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact mul_inv_cancel₀ (by positivity)⟩
theorem uniform_eq (n : ℕ) (f : Fin (n+1) → ℝ≥0∞) :
    expectedValue (OracleSpec.query (spec:=unifSpec) n : ProbComp (Fin (n+1))) f =
    avg (uniformLaw n) f := by
  rw [expectedValue_def,tsum_fintype,avg]
  apply sum_congr rfl
  intro j _
  rw [probOutput_query,mul_comm]
  change f j * ((Fintype.card (Fin (n+1)) : ℝ≥0∞)⁻¹) =
    f j * ENNReal.ofReal ((((n:ℚ)+1)⁻¹ : ℚ) : ℝ)
  simp [ENNReal.ofReal_inv_of_pos (by positivity : (0:ℝ) < n + 1),ENNReal.ofReal_add]

theorem exists_sample {Y : Type} (p : ProbComp Y) : Nonempty (Sample p) := by
  induction p using OracleComp.inductionOn with
  | pure y =>
    exact ⟨⟨Unit,⟨fun _ => 1,fun _ => by decide,by simp⟩,fun _ => by exact zero_lt_one,
      fun _ => y, fun f => by simp⟩⟩
  | query_bind n k ih =>
    let a := fun i => Classical.choice (ih i)
    refine ⟨⟨Atom k a,law (uniformLaw n) k a,?_,fun z => (a z.1).out z.2,?_⟩⟩
    · intro i
      exact mul_pos (by change (0:ℚ) < ((n:ℚ)+1)⁻¹; positivity) ((a i.1).pos i.2)
    · intro f
      rw [expectedValue_bind,uniform_eq]
      have h := exact_law (uniformLaw n) k a (fun y => f y.2)
      dsimp only at h
      rw [h]
      unfold avg
      apply sum_congr rfl
      intro i _
      exact mul_comm _ _
def fixedSample {Y : Type} (p : ProbComp Y) := Classical.choice (exists_sample p)
#print axioms fixedSample
end Mixed
end
end Uniform2754.Compiler.Tape
