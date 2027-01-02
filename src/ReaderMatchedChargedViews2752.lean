import ReaderRow7Suffix2752
import Uniform2752NonceVisibleRun
import Uniform2752NonceVisibleTape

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
open Uniform2754.Compiler.Channel Uniform2754.Compiler.Channel.Live
open ReaderService ReaderService.VisibleDesk
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Ask Run Form live len_eq tapeAt)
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
    (j : Fin (q - 4)) {r : Query} {es : Uniform2754.Compiler.History images2752.sizes}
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
    (j : Fin (q - 4)) {r : Query} {es : Uniform2754.Compiler.History images2752.sizes}
    (ask : Ask c.source c.tree Desk.labels j.val r es)
    (unframed : frame r = none) (eligible : r = padding ∨ cached r es = none) :
    isRow7FeeSnap (leaf.physical.walkViews (machinePrograms images2752) a g u j) :=
  (row7Views_of_matched_ask a leaf g u c hMatches treeEq tapeEq digestEq lookupEq j ask).1.mpr
    ⟨unframed,eligible⟩

section SnapshotReplay
variable {q : ℕ} {B : Type}
    (a : Adversary images2752.sizes) (leaf : ReaderLeaf)
    (g : Game Answer) (u : ReaderAtom q) (c : Copy images2752.sizes B (q - 4))
    (hMatches : c.Matches leaf.desk)
    (treeEq : leaf.physical.tree (machinePrograms images2752) a q = c.tree)
    (tapeEq : Panel.suffix u.2.2 = c.tape)
    (digestEq : u.2.1 = c.digest)
    (lookupEq : opening (config g) u.1 u.2.1 = c.lookup)
    (j : Fin (q - 4))

local notation "snap" => leaf.physical.walkViews (machinePrograms images2752) a g u j

include hMatches treeEq tapeEq digestEq lookupEq in
private theorem matched_snapshot_ask (eligible : isRow7FeeSnap snap ∨ isRow7FreeSnap snap) :
    ∃ r es, Ask c.source c.tree Desk.labels j.val r es := by
  obtain ⟨⟨node,es⟩,rel⟩ := h : c.path j.val
  rw [matched_walkView a leaf g u c hMatches treeEq tapeEq digestEq lookupEq j, h] at eligible
  cases node with
  | done b =>
    have no : False := eligible.elim (fun h => h) (fun h => h)
    exact no.elim
  | sign m k =>
    have no : False := eligible.elim (fun h => h) (fun h => h)
    exact no.elim
  | ask r k => exact ⟨r,es,k,rel,h⟩

include tapeEq in
theorem matched_ask_tape_word {r : Query} {es : Uniform2754.Compiler.History images2752.sizes}
    (ask : Ask c.source c.tree Desk.labels j.val r es) :
    tapeAt c.tape es = BitVec.ofFin (u.2.2 (_root_.Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Suffix.idx j)) := by
  obtain ⟨k,rel,path⟩ := ask
  have running : live (c.path j.val) := by
    rw [path]
    intro b stopped
    contradiction
  have length : es.length = j.val := by
    simpa only [path] using len_eq c.source c.tree Desk.labels j.val running
  have bound : es.length < q - 4 := length.symm ▸ j.isLt
  have index : (⟨es.length,bound⟩ : Fin (q - 4)) = j := Fin.ext length
  rw [tapeAt, dif_pos bound, index, ← tapeEq]
  change BitVec.ofFin (u.2.2 ⟨j.val + 4, by omega⟩) =
    BitVec.ofFin (u.2.2 (_root_.Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Suffix.idx j))
  rw [show (⟨j.val + 4, by omega⟩ : Fin q) = _root_.Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Suffix.idx j from
    Fin.ext (Nat.add_comm _ _)]

include hMatches treeEq tapeEq digestEq lookupEq in
theorem matched_row7FeeSet_iff :
    j ∈ row7FeeSet leaf.physical a g u ↔
      ∃ r es, Ask c.source c.tree Desk.labels j.val r es ∧
        frame r = none ∧ (r = padding ∨ cached r es = none) ∧
        snapVisibleKey snap = (c.entries es,r) := by
  constructor
  · intro held
    have fee : isRow7FeeSnap snap := (Finset.mem_filter.mp held).2
    obtain ⟨r,es,ask⟩ :=
      matched_snapshot_ask a leaf g u c hMatches treeEq tapeEq digestEq lookupEq j (.inl fee)
    have spec := row7Views_of_matched_ask a leaf g u c hMatches treeEq tapeEq digestEq lookupEq j ask
    obtain ⟨fr,cache⟩ := spec.1.mp fee
    exact ⟨r,es,ask,fr,cache,spec.2.2⟩
  · rintro ⟨r,es,ask,fr,cache,_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
      row7FeeSnap_of_matched_ask a leaf g u c hMatches treeEq tapeEq digestEq lookupEq j ask fr cache⟩

include hMatches treeEq tapeEq digestEq lookupEq in
theorem matched_row7FreeSet_iff :
    j ∈ row7FreeSet leaf.physical a g u ↔
      ∃ r es, Ask c.source c.tree Desk.labels j.val r es ∧
        frame r = none ∧ r ≠ padding ∧ cached r es = none ∧ ¬ Form r ∧
        snapVisibleKey snap = (c.entries es,r) ∧
        tapeAt c.tape es = BitVec.ofFin (u.2.2 (_root_.Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Suffix.idx j)) := by
  constructor
  · intro held
    have free : isRow7FreeSnap snap := (Finset.mem_filter.mp held).2
    obtain ⟨r,es,ask⟩ :=
      matched_snapshot_ask a leaf g u c hMatches treeEq tapeEq digestEq lookupEq j (.inr free)
    have spec := row7Views_of_matched_ask a leaf g u c hMatches treeEq tapeEq digestEq lookupEq j ask
    obtain ⟨fr,np,miss,nf⟩ := spec.2.1.mp free
    exact ⟨r,es,ask,fr,np,miss,nf,spec.2.2,matched_ask_tape_word u c tapeEq j ask⟩
  · rintro ⟨r,es,ask,fr,np,miss,nf,_,_⟩
    have spec := row7Views_of_matched_ask a leaf g u c hMatches treeEq tapeEq digestEq lookupEq j ask
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,spec.2.1.mpr ⟨fr,np,miss,nf⟩⟩

end SnapshotReplay

theorem row7Mark_of_matched_ask {q : ℕ} {B : Type}
    (a : Adversary images2752.sizes) (leaf : ReaderLeaf)
    (g : Game Answer) (u : ReaderAtom q) (c : Copy images2752.sizes B (q - 4))
    (hMatches : c.Matches leaf.desk)
    (treeEq : leaf.physical.tree (machinePrograms images2752) a q = c.tree)
    (tapeEq : Panel.suffix u.2.2 = c.tape)
    (digestEq : u.2.1 = c.digest)
    (lookupEq : opening (config g) u.1 u.2.1 = c.lookup)
    (L : List (Entry images2752.sizes) → Query → Finset Answer)
    (j : Fin (q - 4)) {r : Query} {es : Uniform2754.Compiler.History images2752.sizes}
    (ask : Ask c.source c.tree Desk.labels j.val r es)
    (fr : frame r = none) (np : r ≠ padding) (miss : cached r es = none) (nf : ¬ Form r)
    (mem : (tapeAt c.tape es).toFin ∈ L (c.entries es) r) :
    j ∈ row7FreeSet leaf.physical a g u ∧
      let key := snapVisibleKey (leaf.physical.walkViews (machinePrograms images2752) a g u j)
      u.2.2 (_root_.Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Suffix.idx j) ∈ L key.1 key.2 := by
  have spec := row7Views_of_matched_ask a leaf g u c hMatches treeEq tapeEq digestEq lookupEq j ask
  have word := matched_ask_tape_word u c tapeEq j ask
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j,spec.2.1.mpr ⟨fr,np,miss,nf⟩⟩,?_⟩
  dsimp only
  rw [spec.2.2]
  have keyWord : (tapeAt c.tape es).toFin = u.2.2 (_root_.Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Suffix.idx j) := by
    apply Fin.ext
    exact congrArg BitVec.toNat word
  rw [← keyWord]
  exact mem

theorem ordinary_reply_of_no_rule {q : ℕ} {B : Type}
    (c : Copy images2752.sizes B (q - 4)) (es : Uniform2754.Compiler.History images2752.sizes) (r : Query)
    (noRule : c.ruleAt es r = none) : c.answer es r = tapeAt c.tape es := by
  change (c.ruleAt es r).getD (tapeAt c.tape es) = tapeAt c.tape es
  rw [noRule] <;> rfl

#print axioms matched_ask_tape_word
#print axioms matched_row7FeeSet_iff
#print axioms matched_row7FreeSet_iff
#print axioms row7Mark_of_matched_ask
#print axioms ordinary_reply_of_no_rule

#print axioms matched_walkView
#print axioms row7Views_of_matched_ask
#print axioms row7FeeSnap_of_matched_ask
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
