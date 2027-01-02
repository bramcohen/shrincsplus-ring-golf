import ReaderMatchedChargedViews2752
import Uniform2752NonceMarkBill

/-! The live-prefix recurrence in ReaderVisibleBalance2752.md. -/
namespace Uniform2754.Compiler.Tape.ReaderService.MarkCapacity

open ShrincsGolf
open Uniform2754.Menu (Answer)
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Outer.Joint.ExtMeterB.Seed (Form)
open Channel Channel.Live
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

variable {sz : Sizes}

def seenRead (q : Query) : List (Entry sz) → Prop
  | [] => False
  | .read r _ :: E => q = r ∨ seenRead q E
  | .issue _ _ _ :: E => seenRead q E

theorem seenRead_iff_cache (o : Message → Lookup) (q : Query) (es : History sz) :
    seenRead q (es.map (annotate o)) ↔ (cached q es).isSome = true := by
  induction es with
  | nil => simp [seenRead, cached]
  | cons e es ih =>
    cases e with
    | issue m a => exact ih
    | read r w =>
      by_cases eq : q = r
      · subst r
        simp [seenRead, annotate, cached]
      · simp [seenRead, annotate, cached, eq, Ne.symm eq, ih]

def eventRoute (e : Entry sz) (E : List (Entry sz)) : Fin 14 ⊕ IndexAt sz :=
  match e with
  | .issue _ _ _ => .inl 0
  | .read q _ =>
    if (frame q).isSome then .inl 0
    else if q = padding then .inl 6
    else if seenRead q E then .inl 0
    else if Form q then .inl 6
    else .inr (E,q)

def visibleBalance (r : IndexAt sz → Fin 14) : List (Entry sz) → ℕ
  | [] => 0
  | e :: E =>
    let balance := visibleBalance r E
    balance + 1 - (charged balance (offer r (fun _ _ => False) (eventRoute e E))).rate.k

theorem route_lifted_ask (o : Message → Lookup) (back : BitVec 256)
    (es : History sz) (q : Query) (cont : BitVec 256 → Raw sz Bool)
    (rel : Empty × Coord → Bool) (word : BitVec 256) :
    route (observe (session o back (.ask q cont,es),rel)) =
      eventRoute (.read q word) (es.map (annotate o)) := by
  change
    (if (frame q).isSome then .inl 0
      else if q = padding then .inl 6
      else if (cached q (history o back es)).isSome then .inl 0
      else if Form q then .inl 6
      else .inr ((Panel.strip (history o back es)).map (unpackEntry (sz := sz)),q)) = _
  rw [eventRoute, Panel.strip_history, unpack_record]
  by_cases pad : q = padding
  · simp [pad]
  · rw [cache_short o back es pad, ← propext (seenRead_iff_cache o q es)]

#print axioms seenRead_iff_cache
#print axioms route_lifted_ask
end
end Uniform2754.Compiler.Tape.ReaderService.MarkCapacity

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log

open ShrincsGolf
open _root_.Alias29.U2752 (images2752)
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame.Alias29.External (Game config)
open Short2755.Primary.RootGame.Alias29.External.Projection (opening)
open Uniform2754.Compiler.Tape
open Uniform2754.Compiler.Channel Uniform2754.Compiler.Channel.Live
open ReaderService ReaderService.VisibleDesk ReaderService.MarkCapacity
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Run live step_done)
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 22000

theorem matched_visibleBalance {q : ℕ} {B : Type}
    (a : Adversary images2752.sizes) (leaf : ReaderLeaf)
    (g : Game Answer) (u : ReaderAtom q) (c : Copy images2752.sizes B (q - 4))
    (matched : c.Matches leaf.desk)
    (tree : leaf.physical.tree (machinePrograms images2752) a q = c.tree)
    (tape : Panel.suffix u.2.2 = c.tape)
    (digest : u.2.1 = c.digest)
    (lookup : opening (config g) u.1 u.2.1 = c.lookup)
    (r : IndexAt images2752.sizes → Fin 14) (d : Tape (q - 4)) :
    ∀ j ≤ q - 4, live (c.path j) →
      balance padding (proposal leaf.desk r (fun _ _ => False))
        (leaf.physical.walkViews (machinePrograms images2752) a g u) Desk.labels d j =
          visibleBalance r (c.entries (c.path j).1.2) := by
  intro j
  induction j with
  | zero =>
    intro _ _
    rfl
  | succ j ih =>
    intro bound alive
    let i : Fin (q - 4) := ⟨j,bound⟩
    let v := leaf.physical.walkViews (machinePrograms images2752) a g u
    let P := proposal leaf.desk r (fun _ _ => False)
    let old := balance padding P v Desk.labels d j
    have prev : live (c.path j) := by
      intro b stopped
      apply alive b
      change ((c.source.machine c.tree).step Desk.labels (c.path j)).1.1 = _
      rw [step_done c.source c.tree Desk.labels _ b stopped]
      exact stopped
    have prior : old = visibleBalance r (c.entries (c.path j).1.2) := ih i.isLt.le prev
    have advance : balance padding P v Desk.labels d (j + 1) =
        old + 1 - (charged old (offer r (fun _ _ => False) (route (v i)))).rate.k := by
      rw [SixBids.next_balance padding v Desk.labels d P i]
      rw [act_eq leaf.desk r (fun _ _ => False)] <;> rfl
    rw [advance]
    obtain ⟨⟨node,es⟩,rel⟩ := path : c.path j
    have view := matched_walkView a leaf g u c matched tree tape digest lookup i
    rw [path] at view prior
    cases node with
    | done b => exact (prev b (congrArg (fun x => x.1.1) path)).elim
    | sign m k =>
      have next : ∃ payload, (c.path (j + 1)).1.2 = .issue m payload :: es := by
        change ∃ payload, ((c.source.machine c.tree).step Desk.labels (c.path j)).1.2 =
          .issue m payload :: es
        rw [path]
        exact ⟨_,rfl⟩
      obtain ⟨payload,next⟩ := next
      have routeEq : route (v i) = eventRoute (.issue m (c.lookup m) payload) (c.entries es) := by
        rw [view] <;> rfl
      rw [next, routeEq]
      change old + 1 - (_ : ℕ) =
        visibleBalance r (.issue m (c.lookup m) payload :: c.entries es)
      rw [prior] <;> rfl
    | ask query k =>
      have next : ∃ word, (c.path (j + 1)).1.2 = .read query word :: es := by
        change ∃ word, ((c.source.machine c.tree).step Desk.labels (c.path j)).1.2 =
          .read query word :: es
        rw [path]
        exact ⟨_,rfl⟩
      obtain ⟨word,next⟩ := next
      have routeEq : route (v i) = eventRoute (.read query word) (c.entries es) :=
        (congrArg route view).trans
          (route_lifted_ask c.lookup leaf.desk.panel.back es query k rel word)
      rw [next, routeEq]
      change old + 1 - (_ : ℕ) =
        visibleBalance r (.read query word :: c.entries es)
      rw [prior] <;> rfl

#print axioms matched_visibleBalance
theorem matched_visibleFunds {q : ℕ} {B : Type}
    (a : Adversary images2752.sizes) (leaf : ReaderLeaf) (hq : 4 ≤ q)
    (g : Game Answer) (u : ReaderAtom q) (c : Copy images2752.sizes B (q - 4))
    (matched : c.Matches leaf.desk)
    (tree : leaf.physical.tree (machinePrograms images2752) a q = c.tree)
    (tape : Panel.suffix u.2.2 = c.tape)
    (digest : u.2.1 = c.digest)
    (lookup : opening (config g) u.1 u.2.1 = c.lookup)
    (r : IndexAt images2752.sizes → Fin 14) (target : IndexAt images2752.sizes → Answer → Prop)
    (j : Fin (q - 4)) (alive : live (c.path j.val)) :
    funds leaf.desk r target (leaf.stream (machinePrograms images2752) a q g u) u.2.2
      (_root_.Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Suffix.idx j).val = visibleBalance r (c.entries (c.path j.val).1.2) := by
  let pg := machinePrograms images2752
  let v := leaf.stream pg a q g u
  let tagged := (leaf.assign r (fun _ _ => False)).physical
  let svc := tagged.tag pg a q
  have reset := svc.reset (tagged.calm pg a) hq u.2.2 (svc.cleanCore g u)
  have suffix := _root_.Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Suffix.state_tail svc.policy u.2.2 v reset j.val j.isLt.le
  have views : _root_.Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Suffix.tailView v = leaf.physical.walkViews pg a g u :=
    tagged.views_eq pg a g u
  rw [funds_eq leaf.desk r target v u.2.2 (fun _ _ => False) _ (_root_.Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Suffix.idx j).isLt.le]
  calc
    _ = balance padding (proposal leaf.desk r (fun _ _ => False))
          (leaf.physical.walkViews pg a g u) Desk.labels (_root_.Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Suffix.tailTape u.2.2) j.val := by
        change (_root_.Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Suffix.state svc.policy u.2.2 v (4 + j.val)).2 = _
        rw [suffix, views] <;> rfl
    _ = _ := matched_visibleBalance a leaf g u c matched tree tape digest lookup
      r (_root_.Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Suffix.tailTape u.2.2) j.val j.isLt.le alive

#print axioms matched_visibleFunds
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
