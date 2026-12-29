import ReaderInitialLaw2752
import Uniform2752MaskAverage
import Alias29ColumnRebate

/-! ReaderTop2752 §2, source projection. Read the refresh assignment
before installation. The same replica index is used on both sides. -/
namespace Uniform2752.Machine
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Alias29.Contest Alias29.U2754.Images
open Alias29.Shortage.Replay (swapEV)
open ShrincsGolfCandidate.CodeW
open Short2755.Primary.RootGame.Alias29.External.Experiment (Seed original tableMean)
open Short2755.Primary.RootGame.Alias29.External.Projection (TS sameEV)
open Short2755.Primary.RootGame.Counter92 (uniform uniformMean redraw)
open Uniform2752.Reuse.Mask (avgKeys nu)
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 35000

variable (s : Submission) (adv : Adversary s.sizes) (D : Finset Query)

def readerSource (r : Replica (readerBaseDraw s adv D))
    (z : ReaderPopulation r.I) : RawTable × Seed D :=
  ((r.out z.1).1, readerKey z.2.1 z.2.2, (r.out z.1).2.1)

private theorem base_source_mean (f : RawTable × Seed D → ℚ) (hf : ∀ y, 0 ≤ f y) :
    expectedValue (avgKeys nu (original D)) (fun y => ENNReal.ofReal (f y : ℝ)) =
      expectedValue ($ᵗ SecretKey : ProbComp SecretKey) (fun sk =>
        expectedValue (readerBaseDraw s adv D) (fun b =>
          ENNReal.ofReal (f (b.1, sk, b.2.1) : ℝ))) := by
  have ts (v : ENNReal) :
      expectedValue (TS (readerCoinBound s adv)) (fun _ => v) = v :=
    expectedValue_const (by simp) _
  have tab (ρ : RawTable) (sk : SecretKey) :
      expectedValue (tableDraw D) (fun z => ENNReal.ofReal (f (ρ, sk, z) : ℝ)) =
        expectedValue (uniform (↥D → BitVec 256))
          (fun z => ENNReal.ofReal (f (ρ, sk, z) : ℝ)) :=
    (tableMean D (fun z => f (ρ, sk, z)) (fun _ => hf _)).trans
      (uniformMean (fun z => f (ρ, sk, z)) (fun _ => hf _)).symm
  simp only [avgKeys, original, expectedValue_bind, expectedValue_pure, tab]
  rw [swapEV nu ($ᵗ SecretKey : ProbComp SecretKey)]
  simp only [readerBaseDraw, nu, installedDraw, redraw, expectedValue_bind, expectedValue_pure, ts]

def sourceReplica (r : Replica (readerBaseDraw s adv D)) :
    Replica (avgKeys nu (original D)) where
  I := ReaderPopulation r.I
  out := readerSource s adv D r
  mean := by
    intro f hf
    exact (base_source_mean s adv D f hf).trans
      (r.halves (fun sk b => f (b.1, sk, b.2.1)) (fun _ _ => hf _))

/-- No finiteness condition on the quoted amount is needed. -/
theorem readerSource_amount (r : Replica (readerBaseDraw s adv D))
    (amount : RawTable × Seed D → ENNReal) :
    expectedValue (avgKeys nu (original D)) amount =
      expectedValue (uniform (ReaderPopulation r.I)) (fun z => amount (readerSource s adv D r z)) := by
  have law := sameEV (sourceReplica s adv D r).law amount
  rw [expectedValue_map] at law
  exact law

#print axioms sourceReplica
#print axioms readerSource_amount
end
end Uniform2752.Machine
