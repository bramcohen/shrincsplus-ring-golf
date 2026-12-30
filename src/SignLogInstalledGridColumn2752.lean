import SignLogInstalledGridGenuine2752

/-! Restrict a full column experiment to eligible tickets. The same
fallback realizes the physical and free-coordinate laws. -/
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

section
variable {E K V : Type} [Fintype E] {live : E → Prop} {D : Finset Query}
  (P : Template K V live) (coins : E → Coins)
  (original : E → Half → Half → Tables D)

/-- A full experiment before discarding ineligible source records.
Only its output law is compared with the original experiment. -/
structure ColumnLaw where
  sample : Half → Half → E → Tables D → Tables D
  live_eq : ∀ i j (u : {e // live e}) z,
    sample i j u.val z = overlay (P.mask i j D u) (P.fixedTable i j D u) z
  law : ∀ i j c (y : Tables D),
    Fintype.card {w : E × Tables D // (coins w.1, sample i j w.1 w.2) = (c,y)} =
      Fintype.card {e : E // (coins e, original e i j) = (c,y)} * Fintype.card (Tables D)

variable {P coins original}

theorem ColumnLaw.prescribed (L : ColumnLaw P coins original) :
    P.prescribed coins original := by
  intro i j c y
  have count := cylinder_count (H := Unit) live coins (P.mask i j D) (P.fixedTable i j D) c y
  rw [Fintype.card_unit, Nat.mul_one] at count
  rw [← count, ← L.law i j c y]
  let X := {u : {w : E × Tables D × Unit // live w.1} //
    (coins u.val.1, overlay (P.mask i j D ⟨u.val.1,u.property⟩)
      (P.fixedTable i j D ⟨u.val.1,u.property⟩) u.val.2.1) = (c,y)}
  let Y := {w : E × Tables D // (coins w.1,L.sample i j w.1 w.2) = (c,y)}
  let f : X → Y := fun u =>
    ⟨(u.val.val.1,u.val.val.2.1), (Prod.ext rfl
      (L.live_eq i j ⟨u.val.val.1,u.val.property⟩ u.val.val.2.1)).trans u.property⟩
  apply Fintype.card_le_of_injective f
  intro a b h
  have eq := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Prod.fst eq)
    (Prod.ext (congrArg Prod.snd eq) (Subsingleton.elim _ _))))

theorem ColumnLaw.room (L : ColumnLaw P coins original) (n : ℕ) :
    P.room coins original n :=
  P.room_of_prescribed coins original n L.prescribed

#print axioms ColumnLaw.prescribed
#print axioms ColumnLaw.room
end

section
variable {J Z K V : Type} [Fintype Z] [DecidableEq J] (F : J → Failures)
  (T : Tags J Z) (a : Adversary SignerLog.sub.sizes) (D : Finset Query) (R : Type)

structure GenuineSource (K V : Type) where
  recordAt : Member F T a D R → Ordinary SignerLog.sub.sizes K V
  seedAt : Member F T a D R → Loc → BitVec 256
  saltAt : Member F T a D R → Message → BitVec 256
  tree : Member F T a D R → Raw SignerLog.sub.sizes Bool
  labels : Member F T a D R → K × Coord → Label

variable {F T a D R} (G : GenuineSource F T a D R K V)
  (sites : ∀ sk b, request (installationSeed sk) b ∈ D)

def GenuineSource.template : Template K V (eligible F T a D R) where
  layer u := (G.recordAt u).Δ
  tree := G.tree
  labels := G.labels
  gate u i j := (G.recordAt u).installedGate D (key i j) (sites (key i j))
    u.val.2.1.1 (G.seedAt u) (G.saltAt u)
  hd _ _ _ := rfl
  hk _ _ _ := rfl

variable [Fintype R] [Nonempty R] {keys : ProbComp J}

theorem GenuineSource.realize (n : ℕ) (rep : T.Represents keys)
    (L : ColumnLaw (G.template sites) (coinAt T a D R)
      (originalAt T a D R installationSeed sites)) :
    ∃ b : LocalPool (Rows T a D R) D n → Half → Half → Tables D,
      Nonempty (∀ i j, Physical ((G.template sites).expanded n b) a installationSeed sites i j) ∧
      Nonempty (∀ i j, ((G.template sites).expanded n b).freeData i j) := by
  obtain ⟨b, pm⟩ := (G.template sites).realize n installationSeed sites rep (L.room n)
  exact ⟨b, pm, ⟨(G.template sites).fibres n b⟩⟩

#print axioms GenuineSource.realize
end
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
