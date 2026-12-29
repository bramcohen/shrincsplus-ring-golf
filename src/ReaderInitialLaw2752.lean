import ReaderReplica2752
import ReaderDestination2752

/-! ReaderTop2752 §2, before the exchange. Realize the draw on a
population independent of the two halves of the key. -/
namespace Uniform2752.Machine
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Alias29.Contest Alias29.U2754.Images
open ShrincsGolfCandidate.CodeW
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins TS)
open Short2755.Primary.RootGame.Counter92 (uniform uniformMean redraw)
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 35000

/-- Definitionally the key of Uniform2752PlayerPathReal. Keeping the
packing here avoids importing the service and price proofs. -/
def readerKey (a s : Fin (2^128)) : SecretKey := BitVec.ofNat 256 (a.val + 2^128 * s.val)

private theorem readerKey_toNat (a s : Fin (2^128)) : (readerKey a s).toNat = a.val + 2^128 * s.val := by
  unfold readerKey
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have := a.isLt
  have := s.isLt
  omega

def readerKeyEquiv : Fin (2^128) × Fin (2^128) ≃ SecretKey where
  toFun p := readerKey p.1 p.2
  invFun sk :=
    (⟨sk.toNat % 2^128, Nat.mod_lt _ (by decide)⟩,
      ⟨sk.toNat / 2^128, by have := sk.isLt; omega⟩)
  left_inv := by
    rintro ⟨a, b⟩
    apply Prod.ext <;> apply Fin.ext
    · change (readerKey a b).toNat % 2^128 = a.val
      rw [readerKey_toNat]
      have := a.isLt
      omega
    · change (readerKey a b).toNat / 2^128 = b.val
      rw [readerKey_toNat]
      have := a.isLt
      omega
  right_inv := by
    intro sk
    apply BitVec.eq_of_toNat_eq
    rw [readerKey_toNat]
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
  installBase D σ sites (readerKey z.2.1 z.2.2) (r.out z.1)

/-- The same product mean applies before and after installation. -/
theorem Replica.halves {A : Type} {p : ProbComp A} (r : Replica p)
    (g : SecretKey → A → ℚ) (nn : ∀ sk x, 0 ≤ g sk x) :
    expectedValue ($ᵗ SecretKey : ProbComp SecretKey) (fun sk =>
      expectedValue p (fun x => ENNReal.ofReal (g sk x : ℝ))) =
    ENNReal.ofReal (umean (ReaderPopulation r.I)
      (fun z => g (readerKey z.2.1 z.2.2) (r.out z.1)) : ℝ) := by
  let v (sk : SecretKey) := umean r.I (fun i => g sk (r.out i))
  let e : ReaderPopulation r.I ≃ SecretKey × r.I :=
    (Equiv.prodComm _ _).trans (Equiv.prodCongr readerKeyEquiv (Equiv.refl _))
  have avg : umean (ReaderPopulation r.I)
      (fun z => g (readerKey z.2.1 z.2.2) (r.out z.1)) = umean SecretKey v :=
    (umean_equiv e (fun z => g z.1 (r.out z.2))).trans (umean_prod _)
  have step (sk : SecretKey) := r.mean (g sk) (nn sk)
  rw [avg, ← uniformMean v (fun sk => umean_nonneg fun i => nn sk (r.out i))]
  simp only [step]
  apply expectedValue_congr
  intro sk
  simp only [uniform, probOutput_uniformSample]

def readerReplicated (r : Replica (readerBaseDraw s adv D)) :
    Replica (readerDraw s adv D σ sites) where
  I := ReaderPopulation r.I
  out := readerInitial s adv D σ sites r
  mean := by
    intro f hf
    have eq : expectedValue (readerDraw s adv D σ sites) (fun z => ENNReal.ofReal (f z : ℝ)) =
        expectedValue ($ᵗ SecretKey : ProbComp SecretKey) (fun sk =>
          expectedValue (readerBaseDraw s adv D) (fun b =>
            ENNReal.ofReal (f (installBase D σ sites sk b) : ℝ))) := by
      simp only [readerDraw, readerBaseDraw, installedDraw, redraw, expectedValue_bind,
        expectedValue_pure, installBase]
    exact eq.trans (r.halves (fun sk b => f (installBase D σ sites sk b)) (fun _ _ => hf _))

theorem readerInitial_law (r : Replica (readerBaseDraw s adv D)) :
    𝒮[readerDraw s adv D σ sites] =
      𝒮[readerInitial s adv D σ sites r <$> uniform (ReaderPopulation r.I)] :=
  (readerReplicated s adv D σ sites r).law

#print axioms readerKeyEquiv
#print axioms Replica.halves
#print axioms readerReplicated
#print axioms readerInitial_law
end
end Uniform2752.Machine
