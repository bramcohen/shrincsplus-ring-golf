import ReaderReplica2752
import ReaderDestination2752
import Uniform2752PlayerPathReal

/-! ReaderTop2752 §2, before the exchange. Realize the draw on a
population independent of the two halves of the key. -/
namespace Uniform2752.Machine
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Alias29.Contest Alias29.U2754.Images
open ShrincsGolfCandidate.CodeW
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins TS)
open Short2755.Primary.RootGame.Counter92 (uniform uniformMean redraw)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (key key_lo key_hi key_toNat)
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 35000

def readerKeyEquiv : Fin (2^128) × Fin (2^128) ≃ SecretKey where
  toFun p := key p.1 p.2
  invFun sk :=
    (⟨sk.toNat % 2^128, Nat.mod_lt _ (by decide)⟩,
      ⟨sk.toNat / 2^128, by have := sk.isLt; omega⟩)
  left_inv := by
    rintro ⟨a, b⟩
    exact Prod.ext (Fin.ext (key_lo a b)) (Fin.ext (key_hi a b))
  right_inv := by
    intro sk
    apply BitVec.eq_of_toNat_eq
    rw [key_toNat]
    exact Nat.mod_add_div _ _

variable (s : Submission) (adv : Adversary s.sizes) (D : Finset Query)

abbrev ReaderBase (E : Finset Query) := RawTable × (↥E → BitVec 256) × Coins

def readerBaseDraw : ProbComp (ReaderBase D) :=
  installedDraw fun r =>
    uniform (↥D → BitVec 256) >>= fun z =>
      TS (readerCoinBound s adv) >>= fun tp => pure (r, z, tp)

variable (σ : SecretKey → BitVec 128) (sites : ∀ sk a, request (σ sk) a ∈ D)

def installBase (sk : SecretKey) (b : ReaderBase D) : ReaderSample D :=
  (sk, b.1, install (σ sk) D (sites sk) b.1 b.2.1, b.2.2)

def readerInitial (r : Replica (readerBaseDraw s adv D))
    (z : ReaderPopulation r.I) : ReaderSample D :=
  installBase D σ sites (key z.2.1 z.2.2) (r.out z.1)

def readerReplicated (r : Replica (readerBaseDraw s adv D)) :
    Replica (readerDraw s adv D σ sites) where
  I := ReaderPopulation r.I
  out := readerInitial s adv D σ sites r
  mean := by
    intro f hf
    let g (sk : SecretKey) (i : r.I) := f (installBase D σ sites sk (r.out i))
    let e : ReaderPopulation r.I ≃ SecretKey × r.I :=
      (Equiv.prodComm _ _).trans (Equiv.prodCongr readerKeyEquiv (Equiv.refl _))
    have avg : umean (ReaderPopulation r.I) (fun z => f (readerInitial s adv D σ sites r z)) =
        umean SecretKey (fun sk => umean r.I (g sk)) :=
      (umean_equiv e (fun p => g p.1 p.2)).trans (umean_prod _)
    rw [avg, ← uniformMean (fun sk => umean r.I (g sk)) (fun sk => umean_nonneg fun _ => hf _)]
    have eq : expectedValue (readerDraw s adv D σ sites) (fun z => ENNReal.ofReal (f z : ℝ)) =
        expectedValue ($ᵗ SecretKey : ProbComp SecretKey) (fun sk =>
          expectedValue (readerBaseDraw s adv D) (fun b =>
            ENNReal.ofReal (f (installBase D σ sites sk b) : ℝ))) := by
      simp only [readerDraw, readerBaseDraw, installedDraw, redraw, expectedValue_bind,
        expectedValue_pure, installBase]
    rw [eq]
    have step (sk : SecretKey) :
        expectedValue (readerBaseDraw s adv D) (fun b =>
          ENNReal.ofReal (f (installBase D σ sites sk b) : ℝ)) =
        ENNReal.ofReal (umean r.I (g sk) : ℝ) :=
      r.mean (fun b => f (installBase D σ sites sk b)) (fun _ => hf _)
    simp only [step]
    apply expectedValue_congr
    intro sk
    simp only [uniform, probOutput_uniformSample]

theorem readerInitial_law (r : Replica (readerBaseDraw s adv D)) :
    𝒮[readerDraw s adv D σ sites] =
      𝒮[readerInitial s adv D σ sites r <$> uniform (ReaderPopulation r.I)] :=
  (readerReplicated s adv D σ sites r).law

#print axioms readerKeyEquiv
#print axioms readerReplicated
#print axioms readerInitial_law
end
end Uniform2752.Machine
