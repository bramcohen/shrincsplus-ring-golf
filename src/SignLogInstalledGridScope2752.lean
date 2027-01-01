import SignLogInstalledGridBackground2752

/-! One fixed domain for all keys, honest messages, the actual counted
continuation, raw requests and any extra reader coordinates. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open _root_.Alias29.Images.FieldTree (packHdr0)
open ShrincsGolf Finset OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.U2752
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable Laws)
open _root_.Uniform2752.Reader.Prep (Tags)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ev_const)
open _root_.Alias29.U2754.Images (Address request unpackCoefficients install RawTable select gather gather_bij read_installed untouched)
open _root_.Alias29.Contest (footprint)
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

def installationSeed (sk : SecretKey) : BitVec 128 := BitVec.ofNat 128 (sk.toNat / 2^128)

theorem installationSeed_ok (sk : SecretKey) : (installationSeed sk).toNat = sk.toNat / 2^128 := by
  have h := sk.isLt
  have bound : sk.toNat / 2^128 < 2^128 := by omega
  exact Nat.mod_eq_of_lt bound

variable (a : Adversary SignerLog.sub.sizes) (extra : Finset Query)

def honestSites (sk : SecretKey) :=
  footprint (liftM (SignerLog.sub.everyMessageSucceeds sk) : OracleComp World Bool)

def scope : Finset Query :=
  (logDomain a ∪ extra) ∪ univ.biUnion (fun sk : SecretKey =>
    honestSites sk ∪ univ.image (request (installationSeed sk)))

theorem scope_log : logDomain a ⊆ scope a extra := by
  intro q h
  exact mem_union.mpr (.inl (mem_union.mpr (.inl h)))

theorem scope_extra : extra ⊆ scope a extra := by
  intro q h
  exact mem_union.mpr (.inl (mem_union.mpr (.inr h)))

theorem scope_honest (sk : SecretKey) : honestSites sk ⊆ scope a extra := by
  intro q h
  unfold scope
  rw [mem_union,mem_biUnion]
  exact .inr ⟨sk,mem_univ sk,mem_union.mpr (.inl h)⟩

theorem scope_request (sk : SecretKey) (b : Address) :
    request (installationSeed sk) b ∈ scope a extra := by
  unfold scope
  rw [mem_union,mem_biUnion]
  exact .inr ⟨sk,mem_univ sk,mem_union.mpr (.inr (mem_image_of_mem _ (mem_univ b)))⟩

variable {J Z : Type} [Fintype Z] [DecidableEq J] {keys : ProbComp J}
    (F : J → Failures) (T : Tags J Z) (R : Type) [Fintype R] [Nonempty R]
    {K V : Type}

theorem backgroundTransfer (Q N : ℕ) (rep : T.Represents keys) (law : Laws keys F)
    [MemberTab {e // eligible F T a (scope a extra) R e} (scope a extra)]
    (htab : ∀ u : {e // eligible F T a (scope a extra) R e}, MemberTab.tab u = u.val.2.2.1)
    (G : Background F T a (scope a extra) R K V)
    (loc : ∀ i j, (ordinaryWords F T a (scope a extra) R).localMask
      ((G.template installationSeed (scope_request a extra) installationSeed_ok).mask i j (scope a extra)))
    (complete : SignerLog.sub.Completeness) :
    ∃ back : LocalPool (Rows T a (scope a extra) R) (scope a extra) N →
        Half → Half → Tables (scope a extra),
      let P := G.template installationSeed (scope_request a extra) installationSeed_ok
      let B := P.draw (coinAt T a (scope a extra) R) back
      Nonempty {w // B.usable w} ∧
      (Fintype.card {w // ¬ B.usable w} : ℚ) =
        lostMass F T * Fintype.card (LocalPool (Rows T a (scope a extra) R) (scope a extra) N) ∧
      logWin a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean (B.score a Q)) :=
  completeTransfer F T a (scope a extra) R N installationSeed (scope_request a extra) Q rep law
    (G.template installationSeed (scope_request a extra) installationSeed_ok)
    (G.room installationSeed (scope_request a extra) installationSeed_ok N htab loc) (scope_log a extra)
    complete (scope_honest a extra)

/-- Transported-table variant of `backgroundTransfer` accepting `Room` directly from
`prescribed_of_transport` / `matchedRoom2752` without requiring `MemberTab.tab u = u.val.2.2.1`. -/
theorem backgroundTransferWith (Q N : ℕ) (rep : T.Represents keys) (law : Laws keys F)
    [MemberTab {e // eligible F T a (scope a extra) R e} (scope a extra)]
    (G : Background F T a (scope a extra) R K V)
    (room : (G.template installationSeed (scope_request a extra) installationSeed_ok).room
      (coinAt T a (scope a extra) R)
      (originalAt T a (scope a extra) R installationSeed (scope_request a extra)) N)
    (complete : SignerLog.sub.Completeness) :
    ∃ back : LocalPool (Rows T a (scope a extra) R) (scope a extra) N →
        Half → Half → Tables (scope a extra),
      let P := G.template installationSeed (scope_request a extra) installationSeed_ok
      let B := P.draw (coinAt T a (scope a extra) R) back
      Nonempty {w // B.usable w} ∧
      (Fintype.card {w // ¬ B.usable w} : ℚ) =
        lostMass F T * Fintype.card (LocalPool (Rows T a (scope a extra) R) (scope a extra) N) ∧
      logWin a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean (B.score a Q)) :=
  completeTransfer F T a (scope a extra) R N installationSeed (scope_request a extra) Q rep law
    (G.template installationSeed (scope_request a extra) installationSeed_ok)
    room (scope_log a extra) complete (scope_honest a extra)

#print axioms installationSeed_ok
#print axioms scope_log
#print axioms scope_extra
#print axioms scope_honest
#print axioms scope_request
#print axioms backgroundTransfer
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
