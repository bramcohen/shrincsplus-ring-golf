import Uniform2752NonceAllMask
import ReaderFocusedFoot2752

/-! NonceAllMask2752. -/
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


namespace AllRow

open DirectColumn (joinWords physical physical_fixed)
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)



variable (t : Member F T a D R) (i j : Half)

theorem memberMask :
    mask input hb t.val.2.1.1 (pointAt d f t) (d.row t).input (key i j) (MemberTab.tab t) =
      (directPlan hb Q sites (orderedData d (offerInputs input f))).mask i j D t := by
  let O := orderedData d (offerInputs input f)
  let h := ordinaryHash t
  let left := menu input hb t.val.2.1.1 (pointAt d f t) (d.row t).input h
  let right := (prepare (compiled (directRows O hb) Q) t).menu
  have same : Freedom.Same left right := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have eq := same.free_eq (S := (d.row t).seed) (h := h) (g := h) rfl (key i j)
  exact congrArg (fun s : Finset Query => fun q : ↥D => q.val ∈ s) eq

theorem memberFixed (q : D)
    (off : ¬ (directPlan hb Q sites d).mask i j D t q) :
    physical (key i j) (sites (key i j)) t.val.2.1.1
      (joinWords ((d.row t).seed,(d.row t).signing.salt)) (MemberTab.tab t) q =
        (directPlan hb Q sites d).fixedTable i j D t q :=
  physical_fixed (key i j) (prepare (compiled (directRows d hb) Q) t).menu
    (d.row t).seed (d.row t).signing.salt (MemberTab.tab t) (sites (key i j)) t.val.2.1.1 q off

theorem mask_congr {x y : PointOwner} {b c : Menu Supplier.Var}
    (s : x.seed = y.seed) (one : x.one = y.one) (two : x.two = y.two)
    (recEq : b.recorded = c.recorded) (exam : b.examined = c.examined)
    (keep : b.keep = c.keep) (fixed : b.fixed = c.fixed)
    (r : RawTable) (sk : SecretKey) (u : Tables D) :
    mask input hb r x b sk u = mask input hb r y c sk u := by
  let h := extend D ∅ u
  have owner : PointOwner.offers input x r h = PointOwner.offers input y r h := by
    unfold PointOwner.offers
    rw [s,one,two]
  have same : Freedom.Same (menu input hb r x b h) (menu input hb r y c h) := by
    constructor <;> simp only [menu,owner,recEq,exam,keep,fixed]
  have eq := same.free_eq (S := y.seed) (h := h) (g := h) rfl sk
  dsimp only [mask]
  rw [s]
  exact congrArg (fun a : Finset Query => fun q : ↥D => q.val ∈ a) eq

#print axioms memberMask
#print axioms memberFixed
#print axioms mask_congr
end AllRow
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
