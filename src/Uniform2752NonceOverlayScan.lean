import Uniform2752NonceOverlayCarry
import ReaderFocusedFoot2752

/-! NonceOverlayScan2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

open _root_.Alias29.U2752 (legacy2752)
namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)


open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Images.Pk (root merge repeatQ repeats)
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
open Uniform2752.Reader.PlaceLayers
open Uniform2752.Reader.Program (queryList kth)
open Uniform2752.Reader.FocusedFoot (extra_scan_fixed)
open ReturnChoice.Source (mixedOnList)
open TopReplay (normalized keptScan mixed)
attribute [local irreducible] allTrees

variable (t : Member F T a D R) (i j : Half)

theorem scheduledPackets {raw : RawTable} {h g : Hash} (sch : TopReplay.Scheduled raw h g) :
    queryList (mixed raw h) (allTrees 0) = queryList (mixed raw g) (allTrees 0) ∧
    UpperWalk.packet 0 (mixed raw h) = UpperWalk.packet 0 (mixed raw g) := by
  have eq := UpperWalk.onList _ _ (allTrees 0) (mixedOnList sch)
  refine ⟨eq,?_⟩
  funext q
  unfold UpperWalk.packet
  cases cls q with
  | none => rfl
  | some k =>
    change (allSched 0).tp k (mixed raw h) = (allSched 0).tp k (mixed raw g)
    rw [allSched_tp,allSched_tp]
    unfold kth
    rw [eq]

theorem scanOffMask (g : Hash) :
    let G := (directPlan hb Q sites d).gate t i j
    let raw := t.val.2.1.1
    let h := ordinaryHash t
    (∀ q ∈ D, q ∉ freeP G.fams G.Δ G.sk → g q = h q) →
      normalized raw h = normalized raw g ∧ keptScan raw h = keptScan raw g ∧
      ∀ q ∈ rootCells h ((normalized raw h).getD (0,0)), g q = h q := by
  intro G raw h off
  let rs := directRows d hb
  let H : Hash := fun q => if q ∈ D ∧ q ∉ freeP G.fams G.Δ G.sk then G.T q else g q
  have keep : Keeps G D H := fun q m n => if_pos ⟨m,n⟩
  have att : Attached (compiled rs Q t).menu (rs t).seed h (key i j) G :=
    attached (prepare (compiled rs Q)) sites t i j
  have pass (q : Query) (eq : H q = h q) : g q = h q := by
    by_cases hit : q ∈ D ∧ q ∉ freeP G.fams G.Δ G.sk
    · exact off q hit.1 hit.2
    · exact (show H q = g q from if_neg hit).symm.trans eq
  have scan (q : Query) (m : keptScan raw h q) : h q = g q :=
    (pass q (TopReplay.scanRead att keep hb (r := raw)
      (fun _ u => ⟨.inl (.inr u),.inl (.inr u)⟩) q m)).symm
  have sch := (directOffMask d hb Q sites t i j g off).1
  have pair := extra_scan_fixed (r := raw) (h := h) (g := g)
    (fun q m => mixedOnList sch q (TopReplay.firstTree _ q m)) scan
  refine ⟨pair.1,pair.2,?_⟩
  intro q mem
  exact pass q (rootRead att keep hb ((normalized raw h).getD (0,0))
    (fun _ u => ⟨.inr u,.inr u⟩) q mem)

#print axioms scheduledPackets
#print axioms scanOffMask
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
