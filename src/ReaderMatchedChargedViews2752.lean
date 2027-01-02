import ReaderRow7Suffix2752
import Uniform2752NonceVisibleRun

/-! A matched ordinary ask gives the corresponding eligible desk snapshot. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log

open ShrincsGolf
open _root_.Alias29.U2752 (images2752)
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame.Alias29.External (Game config)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame opening)
open Uniform2754.Compiler.Tape
open Channel Channel.Live
open ReaderService ReaderService.VisibleDesk
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Ask Run)
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem row7FeeSnap_of_matched_ask {q : ℕ} {B : Type}
    (a : Adversary images2752.sizes) (leaf : ReaderLeaf)
    (g : Game Answer) (u : ReaderAtom q) (c : Copy images2752.sizes B (q - 4))
    (hMatches : c.Matches leaf.desk)
    (treeEq : leaf.physical.tree (machinePrograms images2752) a q = c.tree)
    (tapeEq : Panel.suffix u.2.2 = c.tape)
    (digestEq : u.2.1 = c.digest)
    (lookupEq : opening (config g) u.1 u.2.1 = c.lookup)
    (j : Fin (q - 4)) {r : Query} {es : History images2752.sizes}
    (ask : Ask c.source c.tree Desk.labels j.val r es)
    (unframed : frame r = none) (eligible : r = padding ∨ cached r es = none) :
    isRow7FeeSnap (leaf.physical.walkViews (machinePrograms images2752) a g u j) := by
  let o := opening (config g) u.1 u.2.1
  let service := (leaf.desk.panel.schemaAt u.2.1 o).service (Panel.suffix u.2.2)
  have serviceEq : service = c.target leaf.desk := by
    change (leaf.desk.panel.schemaAt u.2.1 (opening (config g) u.1 u.2.1)).service
      (Panel.suffix u.2.2) = (leaf.desk.panel.schemaAt c.digest c.lookup).service c.tape
    rw [lookupEq, digestEq, tapeEq]
  have runEq : Run service (leaf.physical.tree (machinePrograms images2752) a q) Desk.labels j.val =
      c.path j.val := by
    rw [serviceEq, treeEq]
    exact c.run_eq_on leaf.desk hMatches j.val j.isLt.le
  obtain ⟨continuation, rel, run⟩ := ask
  change isRow7FeeSnap
    (let w := Run service (leaf.physical.tree (machinePrograms images2752) a q) Desk.labels j.val
     observe (session o leaf.desk.panel.back w.1, w.2))
  rw [runEq, run]
  change (frame r).isSome = false ∧
    (r = padding ∨ (cached r (history o leaf.desk.panel.back es)).isSome = false)
  refine ⟨by simp only [unframed, Option.isSome_none], ?_⟩
  by_cases pad : r = padding
  · exact .inl pad
  · have miss := eligible.resolve_left pad
    exact .inr (by simp only [cache_short o leaf.desk.panel.back es pad, miss, Option.isSome_none])

#print axioms row7FeeSnap_of_matched_ask
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
