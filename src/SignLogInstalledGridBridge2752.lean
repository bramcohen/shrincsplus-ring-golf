import SignLogInstalledGridAssembly2752
import SignLogInstalledGridPath2752

/-! The exact retained price, readiness count and active sign comparison
on one carrier. The current-grant payload equality is the S11 input. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolf Finset OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.U2752
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable Laws)
open _root_.Uniform2752.Reader.Prep (Tags)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ev_const)
open _root_.Alias29.U2754.Images (request unpackCoefficients install)
open _root_.Alias29.Contest (footprint machinePrograms)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Uniform2754.Compiler
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Windows (biasFactor)
open scoped Classical BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 10000

section Writer
variable {Ω K V : Type} {D : Finset Query} {N : ℕ}
  (B : Draw Ω K V N D) (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
  (Active : {w // B.usable w} → Half → Half → ℕ → Prop)

/-- The hypotheses of the sign comparison in installedPath2752_place. -/
def AtSign (result : {w // B.usable w} → Half → Half → ℕ → Prop) : Prop :=
  ∀ (u : {w // B.usable w}) i j, B.keep a Q u.val i j →
    ¬ IGen (key i j) (B.served u) (B.tree u) (B.labels u) N →
    (¬ ∃ n < N, gridIEP B.layer B.suffix B.tree B.labels B.gate u i j n) →
    ∀ n < N, real (machinePrograms SignerLog.sub) (key i j) (B.oracle u i j)
        (B.served u) (B.tree u) n = Run (B.served u) (B.tree u) (B.labels u) n →
      IsSign (B.served u) (B.tree u) (B.labels u) n → Active u i j n → result u i j n

def LastWriter : Prop :=
  AtSign B a Q Active fun u i j n =>
    ¬ Diff (machinePrograms SignerLog.sub) (key i j) (B.oracle u i j)
      (B.served u) (B.tree u) (B.labels u) (Run (B.served u) (B.tree u) (B.labels u) n)

theorem writer_of_pack {Y : Type} (encode : Y → Bytes SignerLog.sub.sizes.signature)
    (covers : ∀ sk, footprint (liftM (SignerLog.sub.everyMessageSucceeds sk) :
      OracleComp World Bool) ⊆ D)
    (pack : AtSign B a Q Active (fun u i j => B.commonPack u i j encode)) :
    LastWriter B a Q Active := by
  intro u i j keep gen ie n hn eq sign act
  exact B.signAgreement a Q u i j encode (covers _) keep n sign
    (pack u i j keep gen ie n hn eq sign act)
end Writer

section CarrierPath
variable {J Z K V : Type} [Fintype Z] [DecidableEq J] {keys : ProbComp J}
  {F : J → Failures} {T : Tags J Z} {a : Adversary SignerLog.sub.sizes}
  {D : Finset Query} {R : Type} {N : ℕ} {σ : SecretKey → BitVec 128}
  {sites : ∀ sk b, request (σ sk) b ∈ D} (C : Assembly F T a D R N σ sites K V)

/-- The predicate consumed by the reader is exactly the one counted
by carrier_count, including on zero-weight source leaves. -/
theorem Assembly.usable_eq : C.draw.usable = ready F T a D R N := rfl

variable [Fintype R] (Q : ℕ)
    (Active : Live F T a D R N → Half → Half → ℕ → Prop)

structure Bridge : Prop where
  use_eq : C.draw.usable = ready F T a D R N
  active_source : Nonempty (Live F T a D R N)
  count : (Fintype.card {w // ¬ C.draw.usable w} : ℚ) =
    lostMass F T * Fintype.card (Carrier T a D R N)
  small : lostMass F T ≤ 1/2^160
  transfer : logWin a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean (C.draw.score a Q))
  x1 : ∀ w i j, C.draw.score a Q w i j ≤ 1
  hX : ∀ (u : Live F T a D R N) i j,
    C.draw.score a Q u.val i j ≤ ind (C.draw.keep a Q u.val i j)
  success : ∀ (u : Live F T a D R N) i j, C.draw.keep a Q u.val i j → ∀ m,
    (SignerLog.sub.exec (C.draw.oracle u i j) .sign (key i j,m)).exit = .success
  lastWriter : LastWriter C.draw a Q Active

theorem Assembly.bridge [Nonempty R] {Y : Type} (encode : Y → Bytes SignerLog.sub.sizes.signature)
    (rep : T.Represents keys) (law : Laws keys F)
    (high : ∀ sk, (σ sk).toNat = sk.toNat / 2^128)
    (stable : ∀ i j, Stable (C.plan i j))
    (domain : logDomain a ⊆ D) (complete : SignerLog.sub.Completeness)
    (covers : ∀ sk, footprint (liftM (SignerLog.sub.everyMessageSucceeds sk) :
      OracleComp World Bool) ⊆ D)
    (pack : AtSign C.draw a Q Active (fun u i j => C.draw.commonPack u i j encode)) :
    Bridge C Q Active := by
  obtain ⟨live,count,transfer⟩ := C.transfer Q rep law high stable domain complete covers
  exact ⟨C.usable_eq,live,count,lost_small F T rep law,transfer,C.draw.score_le a Q,
    fun u i j => (C.draw.score_eq a Q u.val i j).le,
    fun u i j keep m => (C.draw.readback a Q u i j (covers _) keep m).1,
    writer_of_pack C.draw a Q Active encode covers pack⟩

#print axioms writer_of_pack
#print axioms Assembly.usable_eq
#print axioms Assembly.bridge
end CarrierPath
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
