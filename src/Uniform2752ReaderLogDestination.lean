import ReaderDestinationGrid2752
import Uniform2752ReaderLogSource

/-! The failure-log destination is matched jointly over exteriors and completions.
All copies of a placement have one common key and issue loss test. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Reuse.Mask
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752
open _root_.Alias29.Contest (machinePrograms)
open Strong2754.Physical (decoderP)


open ReaderService
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)
attribute [local irreducible] frame
open _root_.Uniform2752.Machine (ReaderBase ReaderSample readerBaseDraw readerInitial readerIndicator
  installBase readerKey installedWin_permuted lossAndSign)
open _root_.Uniform2752.Machine.Completion (Copies Halves Places PreservesInstalled destination_grid)
open _root_.Alias29.Contest (footprint)
open _root_.Alias29.U2754.Images (request)
open ShrincsGolf (SecretKey World HashSpec withRandomOracle)
namespace Cmp
open _root_.Uniform2752.Machine.Completion

variable (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (Q : ℕ)
    (D : Finset ShrincsGolf.Query) (domain : logDomain a ⊆ D)
    (σ : SecretKey → BitVec 128) (lost : SecretKey → OracleComp HashSpec Bool)
    {E : Type} [Fintype E] [Nonempty E] [DecidableEq E]
    (C : E × Halves → Type) [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (x : ∀ w j, C (w,j) → ReaderBase D)
    (y : ∀ w j, C (w,j) → ReaderSample D)

private theorem book_sites {D : Finset ShrincsGolf.Query}
    (sub : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (seed : BitVec 128)
    (j : _root_.Alias29.U2754.Images.Address) : _root_.Alias29.U2754.Images.request seed j ∈ D :=
  sub (_root_.Alias29.U2754.Images.Bank.included (q := _root_.Alias29.U2754.Images.request seed j) rfl)

theorem sites (domain : logDomain a ⊆ D) (σ : SecretKey → BitVec 128) :
    ∀ sk j, _root_.Alias29.U2754.Images.request (σ sk) j ∈ D :=
  fun sk j => book_sites ((log_book_sub a).trans domain) (σ sk) j

def destination (lost : SecretKey → OracleComp HashSpec Bool)
    (C : E × Halves → Type) (y : ∀ w j, C (w,j) → ReaderSample D) : PairValues (Copies C) :=
  readerIndicator (Ω := Copies C) (D := D) SignerLog.sub a Q lost (fun z => y z.1.1 z.2 (z.1.2 (z.1.1,z.2)))

theorem transfer (h : Places C x (readerBaseDraw SignerLog.sub a D))
    (law : PreservesInstalled C x
      (fun j => installBase D σ (sites a D domain σ) (readerKey j.1 j.2)) y)
    (coverLost : ∀ sk, footprint (liftM (lost sk) : OracleComp World Bool) ⊆ D)
    (covers : ∀ sk m, footprint (liftM (lossAndSign SignerLog.sub lost sk m) :
      OracleComp World _) ⊆ D)
    (key : ∀ sk, Pr[fun b => b = true | withRandomOracle (lost sk)] ≤ 717 / 2^142)
    (tail : ∀ sk m, Pr[fun p => p.1 = false ∧ p.2.output = none |
      withRandomOracle (lossAndSign SignerLog.sub lost sk m)] ≤ 1 / 2^395) :
    logWin a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor *
      castQ (gridMean (destination a Q D lost C y)) := by
  let j₀ : Halves := (0,0)
  let r := _root_.Uniform2752.Machine.Completion.base C x h j₀
  obtain ⟨d, hd⟩ := destination_grid SignerLog.sub a D C x h j₀ σ (sites a D domain σ) y law
  have eq : destination a Q D lost C y =
      readerIndicator (Ω := Copies C) (D := D) SignerLog.sub a Q lost
        (fun z => readerInitial SignerLog.sub a D σ (sites a D domain σ) r (d z)) := by
    unfold destination
    refine congrArg (readerIndicator SignerLog.sub a Q lost (Ω := Copies C) (D := D)) ?_
    exact funext fun z => (hd z).2.symm
  rw [eq]
  exact installedWin_permuted SignerLog.sub a Q D ((log_domain_sub a).trans domain)
    σ (sites a D domain σ) lost coverLost covers key tail r d d.injective

end Cmp
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
