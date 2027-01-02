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
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Ask Run Form)
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem matched_walkView {q : ℕ} {B : Type}
    (a : Adversary images2752.sizes) (leaf : ReaderLeaf)
    (g : Game Answer) (u : ReaderAtom q) (c : Copy images2752.sizes B (q - 4))
    (hMatches : c.Matches leaf.desk)
    (treeEq : leaf.physical.tree (machinePrograms images2752) a q = c.tree)
    (tapeEq : Panel.suffix u.2.2 = c.tape)
    (digestEq : u.2.1 = c.digest)
    (lookupEq : opening (config g) u.1 u.2.1 = c.lookup)
    (j : Fin (q - 4)) :
    leaf.physical.walkViews (machinePrograms images2752) a g u j =
      observe (session c.lookup leaf.desk.panel.back (c.path j.val).1,(c.path j.val).2) := by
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
  change (let w := Run service (leaf.physical.tree (machinePrograms images2752) a q) Desk.labels j.val
    observe (session o leaf.desk.panel.back w.1, w.2)) = _
  rw [runEq, lookupEq]

theorem row7Views_of_matched_ask {q : ℕ} {B : Type}
    (a : Adversary images2752.sizes) (leaf : ReaderLeaf)
    (g : Game Answer) (u : ReaderAtom q) (c : Copy images2752.sizes B (q - 4))
    (hMatches : c.Matches leaf.desk)
    (treeEq : leaf.physical.tree (machinePrograms images2752) a q = c.tree)
    (tapeEq : Panel.suffix u.2.2 = c.tape)
    (digestEq : u.2.1 = c.digest)
    (lookupEq : opening (config g) u.1 u.2.1 = c.lookup)
    (j : Fin (q - 4)) {r : Query} {es : History images2752.sizes}
    (ask : Ask c.source c.tree Desk.labels j.val r es) :
    let v := leaf.physical.walkViews (machinePrograms images2752) a g u j
    (isRow7FeeSnap v ↔ frame r = none ∧ (r = padding ∨ cached r es = none)) ∧
    (isRow7FreeSnap v ↔ frame r = none ∧ r ≠ padding ∧ cached r es = none ∧ ¬ Form r) ∧
      snapVisibleKey v = (c.entries es,r) := by
  dsimp only
  obtain ⟨continuation,rel,run⟩ := ask
  rw [matched_walkView a leaf g u c hMatches treeEq tapeEq digestEq lookupEq j,run]
  let xs := history c.lookup leaf.desk.panel.back es
  constructor
  · change ((frame r).isSome = false ∧ (r = padding ∨ (cached r xs).isSome = false)) ↔ _
    by_cases pad : r = padding
    · cases frame r <;> simp [pad]
    · have same : cached r xs = cached r es := cache_short c.lookup leaf.desk.panel.back es pad
      rw [same]
      cases frame r <;> cases cached r es <;> simp [pad]
  · constructor
    · change ((frame r).isSome = false ∧ r ≠ padding ∧ (cached r xs).isSome = false ∧ ¬ Form r) ↔ _
      by_cases pad : r = padding
      · simp [pad]
      · have same : cached r xs = cached r es := cache_short c.lookup leaf.desk.panel.back es pad
        rw [same]
        cases frame r <;> cases cached r es <;> simp [pad]
    · change ((Panel.strip xs).map unpackEntry,r) = (c.entries es,r)
      unfold xs
      rw [Panel.strip_history, unpack_record]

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
    isRow7FeeSnap (leaf.physical.walkViews (machinePrograms images2752) a g u j) :=
  (row7Views_of_matched_ask a leaf g u c hMatches treeEq tapeEq digestEq lookupEq j ask).1.mpr
    ⟨unframed,eligible⟩

#print axioms matched_walkView
#print axioms row7Views_of_matched_ask
#print axioms row7FeeSnap_of_matched_ask
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
