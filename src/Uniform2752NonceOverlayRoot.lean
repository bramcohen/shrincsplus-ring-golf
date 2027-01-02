import Uniform2752NonceOverlayScan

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
open Uniform2752.Reader.Program (queryList)
open Uniform2752.Reader.FocusedFoot (extra_scan_fixed)
open ReturnChoice.Source (mixedOnList)
open TopReplay (normalized keptScan mixed)
attribute [local irreducible] allTrees

variable (t : Member F T a D R) (i j : Half)

theorem packetRoot_eq {h g : Hash} (p : Node × Node)
    (agree : ∀ q ∈ rootCells h p, g q = h q) :
    rootCells h p = rootCells g p ∧ packetKey h p = packetKey g p := by
  have first := agree (merge (KeygenTie.narrow p)) (by simp [rootCells])
  have second := agree (repeatQ 0 (h (merge (KeygenTie.narrow p)))) (by simp [rootCells])
  have third := agree (repeatQ 1 (h (repeatQ 0 (h (merge (KeygenTie.narrow p)))))) (by simp [rootCells])
  constructor
  · simp only [rootCells,first,second]
  · change evalWithAnswerFn h (root (KeygenTie.narrow p)) =
      evalWithAnswerFn g (root (KeygenTie.narrow p))
    simp only [root,repeats,evalWithAnswerFn_bind,evalWithAnswerFn_pure,
      evalWithAnswerFn_hQuery,first,second,third]

theorem overlayScan (z : Tables D) :
    let raw := t.val.2.1.1
    let h := ordinaryHash t
    let mask := (directPlan hb Q sites d).mask i j D t
    let g := extend D ∅ (overlay mask (MemberTab.tab t) z)
    let p := (normalized raw h).getD (0,0)
    let p' := (normalized raw g).getD (0,0)
    queryList (mixed raw h) (allTrees 0) = queryList (mixed raw g) (allTrees 0) ∧
      UpperWalk.packet 0 (mixed raw h) = UpperWalk.packet 0 (mixed raw g) ∧
      normalized raw h = normalized raw g ∧ keptScan raw h = keptScan raw g ∧
      rootCells h p = rootCells g p' ∧ packetKey h p = packetKey g p' := by
  intro raw h mask g p p'
  have off (q : Query) (mem : q ∈ D) (n : ¬ mask ⟨q,mem⟩) : g q = h q := by
    simp only [g,h,ordinaryHash,extend,dif_pos mem,overlay,if_neg n]
  have pk := scheduledPackets (directOffMask d hb Q sites t i j g (fun q m => off q m)).1
  obtain ⟨norm,scan,read⟩ := scanOffMask d hb Q sites t i j g (fun q m => off q m)
  refine ⟨pk.1,pk.2,norm,scan,?_⟩
  have pair : p = p' := congrArg (fun x : Option (Node × Node) => x.getD (0,0)) norm
  rw [← pair]
  exact packetRoot_eq p read

#print axioms packetRoot_eq
#print axioms overlayScan
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
