import ReaderMeasureFootStable2752
import Uniform2752NonceTopOptional

/-! # Focused policy footprint, replacement, and scan stability (N2 / Risk #5)

Provides:
* `focus`, `focusedCalls`, `localNeed`, and `local_checked`: replaces unfocused
  `Owner.need` with `E`-focused `localNeed`, proving both `Owner.first` equivalence
  and `localNeed` stability under agreement on `localNeed`.
* `focusedFoot`, `focused_replace`, `focusedFoot_same`, and `focusedFreeze_eq`:
  5-layer replacement and footprint stability matching Risk #2's focused owner calls
  (`1.1.1.11.8`, `1.1.1.13.3.8.10.1`).
* `queryList_and_eval_eq` and `extra_scan_fixed`: oracle-program trace and
  `TopReplay.normalized` / `TopReplay.keptScan` stability.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 550

namespace Uniform2752.Reader.FocusedFoot
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open Alias29.Shortage (Ans)
open Alias29.U2754.Images (RawTable)
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.CountScreen (newCT)
open Uniform2752.Reuse.Mask (layoutDeep)
open Uniform2752.Reuse.Mask.LogRows
open Uniform2752.Reader.Prep.Measure
open Uniform2752.Reader.Program (queryList queryList_cons)

open scoped Classical
attribute [local irreducible] layoutDeep
noncomputable section

/-! ## 1. Focused owner calls and `localNeed` -/

section FocusedOwner
variable {D : Finset Query}

/-- Zero out leaf-block coordinates outside `E p`. -/
def focus (E : P → Query → Prop) (p : P) (z : Owner.Row D p) : Owner.Row D p :=
  fun j => if E p ((layoutDeep D).leaf.block p j).val then z j else 0

/-- Replace `C.ownerExitOne` by the `E`-focused first-exit predicate. -/
def focusedCalls (E : P → Query → Prop) (R : MachineState → ℕ → Prop)
    (entry : P → Fin (newCT 0) → MachineState) (C : Calls D) : Calls D :=
  { C with ownerExitOne := fun p k z =>
      Owner.first R (Owner.extend p (focus E p z)) (entry p k) }

/-- Coordinates read by the live focused owner trace inside `E p`. -/
def localNeed (R : MachineState → ℕ → Prop) (E : P → Query → Prop)
    (p : P) (start : MachineState) (x : D → Ans) (d : D) : Prop :=
  let b := (layoutDeep D).leaf.block p
  ∃ j, b j = d ∧ E p d.val ∧
    Owner.touched R (Owner.extend (D := D) p (focus E p (fun k => x (b k)))) start d.val

/-- Agreement on `localNeed` preserves both the focused `Owner.first` outcome and
the `localNeed` set itself. -/
theorem local_checked (R : MachineState → ℕ → Prop) (E : P → Query → Prop)
    (p : P) (start : MachineState) (x y : D → Ans)
    (agree : ∀ d, localNeed R E p start x d → x d = y d) :
    (Owner.first R
        (Owner.extend (D := D) p (focus E p (fun k => x ((layoutDeep D).leaf.block p k)))) start ↔
     Owner.first R
        (Owner.extend (D := D) p (focus E p (fun k => y ((layoutDeep D).leaf.block p k)))) start) ∧
    localNeed R E p start x = localNeed R E p start y := by
  let b := (layoutDeep D).leaf.block p
  have keep : Owner.Retained R
      (Owner.extend (D := D) p (focus E p (fun k => x (b k))))
      (Owner.extend (D := D) p (focus E p (fun k => y (b k)))) start := by
    intro i live
    apply Owner.Letters.same
    intro j hit
    unfold focus
    by_cases hE : E p (b j).val
    · rw [if_pos hE, if_pos hE]
      exact agree (b j) ⟨j, rfl, hE, i, live, hit⟩
    · rw [if_neg hE, if_neg hE]
  refine ⟨Owner.first_retained R keep, ?_⟩
  funext d
  unfold localNeed
  dsimp only
  rw [Owner.touched_eq R keep]

/-! ## 2. 5-layer focused footprint (`focusedFoot`), `focused_replace`, `focusedFoot_same` -/

/-- Focused 5-layer footprint replacing `Policy.lastLayer` with `localNeed`. -/
def focusedFoot (a : Policy D) (E : P → Query → Prop) (x : D → Ans) (d : D) : Prop :=
  a.extra d ∨ (∃ l n, l < 4 ∧ ∃ i j, endpoint a.hb l n i j = d) ∨
  a.firstLayer x d ∨ (top a.hb a.calls).need a.hb a.calls.ht2 x d ∨
  (suffix a.hb a.calls).need a.hb a.calls.ht1 x d ∨
  (branch a.hb a.calls).need a.hb a.calls.ht0 x d ∨
  (∃ p, clearAt a.hb a.calls p x ∧
    localNeed a.retry E p (a.entry p (ownerCarry a.hb a.calls p x)) x d)

/-- Agreement on `focusedFoot a E x` yields `LogRows.Replacement` for `focusedCalls`. -/
theorem focused_replace (a : Policy D) (E : P → Query → Prop) (x y : D → Ans)
    (same : ∀ d, focusedFoot a E x d → x d = y d) :
    Replacement a.hb (focusedCalls E a.retry a.entry a.calls) x y := by
  have hht3 : (a.calls.ht3 (tau a.hb 3 0 x)).Kept (fun j => j.val) (focusedFoot a E x) x :=
    (a.calls.ht3 (tau a.hb 3 0 x)).keep_need (fun j => j.val) (focusedFoot a E x) x
      (fun j h => .inr (.inr (.inl ⟨j, rfl, h⟩)))
  have hht2 : ∀ b, (top a.hb a.calls).kept a.hb a.calls.ht2 b (focusedFoot a E x) x :=
    (top a.hb a.calls).keep_need a.hb a.calls.ht2 x (focusedFoot a E x)
      (fun d h => .inr (.inr (.inr (.inl h))))
  have hht1 : ∀ b, (suffix a.hb a.calls).kept a.hb a.calls.ht1 b (focusedFoot a E x) x :=
    (suffix a.hb a.calls).keep_need a.hb a.calls.ht1 x (focusedFoot a E x)
      (fun d h => .inr (.inr (.inr (.inr (.inl h)))))
  have hht0 : ∀ b, (branch a.hb a.calls).kept a.hb a.calls.ht0 b (focusedFoot a E x) x :=
    (branch a.hb a.calls).keep_need a.hb a.calls.ht0 x (focusedFoot a E x)
      (fun d h => .inr (.inr (.inr (.inr (.inr (.inl h))))))
  refine ⟨?_, hht3.together same,
    fun b => (top a.hb a.calls).of_kept a.hb a.calls.ht2 b (hht2 b) same,
    fun b => (suffix a.hb a.calls).of_kept a.hb a.calls.ht1 b (hht1 b) same,
    fun b => (branch a.hb a.calls).of_kept a.hb a.calls.ht0 b (hht0 b) same,
    ?_⟩
  · intro l n hl
    unfold tau
    funext i j
    rw [same _ (.inr (.inl ⟨l, n, hl, i, j, rfl⟩))]
  · intro p on
    exact (local_checked a.retry E p (a.entry p (ownerCarry a.hb a.calls p x)) x y
      (fun d hd => same d (.inr (.inr (.inr (.inr (.inr (.inr ⟨p, on, hd⟩)))))))).1

/-- `focusedFoot` is invariant under arbitrary modifications outside `focusedFoot a E x`. -/
theorem focusedFoot_same (a : Policy D) (E : P → Query → Prop) (x y : D → Ans)
    (same : ∀ d, focusedFoot a E x d → x d = y d) :
    focusedFoot a E x = focusedFoot a E y := by
  have r := focused_replace a E x y same
  have hfirst : a.firstLayer x = a.firstLayer y := by
    have t : (a.calls.ht3 (tau a.hb 3 0 x)).need (fun j => x j.val) =
        (a.calls.ht3 (tau a.hb 3 0 y)).need (fun j => y j.val) := by
      rw [← r.endpoints 3 0 (by decide)]
      exact (a.calls.ht3 _).need_same _ r.ht3
    funext d
    unfold Policy.firstLayer
    rw [t]
  have two := (top a.hb a.calls).need_same a.hb a.calls.ht2 x y
    (fun b => by
      have h : (top a.hb a.calls).prev b x = (top a.hb a.calls).prev b y := r.three
      rw [Step.tag, Step.tag, h, r.endpoints 2 _ (by decide)]) r.ht2
  have one := (suffix a.hb a.calls).need_same a.hb a.calls.ht1 x y
    (fun b => by
      have h : (suffix a.hb a.calls).prev b x = (suffix a.hb a.calls).prev b y := (r.two b.2).2
      rw [Step.tag, Step.tag, h, r.endpoints 1 _ (by decide)]) r.ht1
  have zero := (branch a.hb a.calls).need_same a.hb a.calls.ht0 x y
    (fun b => by
      have h : (branch a.hb a.calls).prev b x = (branch a.hb a.calls).prev b y := (r.one b.2).2
      rw [Step.tag, Step.tag, h, r.endpoints 0 _ (by decide)]) r.ht0
  have hlast :
      (fun d => ∃ p, clearAt a.hb a.calls p x ∧
        localNeed a.retry E p (a.entry p (ownerCarry a.hb a.calls p x)) x d) =
      (fun d => ∃ p, clearAt a.hb a.calls p y ∧
        localNeed a.retry E p (a.entry p (ownerCarry a.hb a.calls p y)) y d) := by
    funext d
    apply propext
    refine exists_congr fun p => ?_
    have hclear : clearAt a.hb a.calls p x ↔ clearAt a.hb a.calls p y := r.cleared p
    have hcarry : ownerCarry a.hb a.calls p x = ownerCarry a.hb a.calls p y := r.carry p
    rw [← hclear, ← hcarry]
    refine and_congr_right fun on => ?_
    have hloc := (local_checked a.retry E p (a.entry p (ownerCarry a.hb a.calls p x)) x y
      (fun q hq => same q (.inr (.inr (.inr (.inr (.inr (.inr ⟨p, on, hq⟩)))))))).2
    rw [hloc]
  funext d
  unfold focusedFoot
  rw [hfirst, two, one, zero]
  exact congrArg (fun P => a.extra d ∨ (∃ l n, l < 4 ∧ ∃ i j, endpoint a.hb l n i j = d) ∨
    a.firstLayer y d ∨ (top a.hb a.calls).need a.hb a.calls.ht2 y d ∨
    (suffix a.hb a.calls).need a.hb a.calls.ht1 y d ∨
    (branch a.hb a.calls).need a.hb a.calls.ht0 y d ∨ P) (congrFun hlast d)

def focusedFreeze (a : Policy D) (E : P → Query → Prop) (x : D → Ans) (d : D) : Option Ans :=
  if focusedFoot a E x d then some (x d) else none

theorem focusedFreeze_eq (a : Policy D) (E : P → Query → Prop) (x y : D → Ans)
    (same : ∀ d, focusedFoot a E x d → x d = y d) :
    focusedFreeze a E x = focusedFreeze a E y := by
  funext d
  unfold focusedFreeze
  rw [← focusedFoot_same a E x y same]
  by_cases h : focusedFoot a E x d
  · rw [if_pos h, if_pos h, same d h]
  · simp [h]

end FocusedOwner

/-! ## 3. Oracle-program trace & extra-scan stability (`extra_scan_fixed`) -/

/-- If two hash tables agree on every query asked by `p` under `x`, then `p` asks the
same query list and evaluates to the same result under `y`. -/
theorem queryList_and_eval_eq {β : Type} (p : OracleComp HashSpec β) (x y : Query → BitVec 256)
    (same : ∀ q ∈ queryList x p, x q = y q) :
    queryList x p = queryList y p ∧ evalWithAnswerFn x p = evalWithAnswerFn y p := by
  induction p using OracleComp.inductionOn with
  | pure b => exact ⟨rfl, rfl⟩
  | query_bind q t next ih =>
    have hq : x q = y q := same q (by rw [queryList_cons]; exact List.mem_cons_self)
    have hrest := ih (x q) fun r hr => same r (by rw [queryList_cons]; exact List.mem_cons_of_mem q hr)
    constructor
    · rw [queryList_cons, queryList_cons, ← hq, hrest.1]
    · rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_query,
        evalWithAnswerFn_query, ← hq, hrest.2]

/-- Agreement on the top-leaf queries (under `mixed r`) and on `TopReplay.keptScan r h`
preserves both `TopReplay.normalized r` and `TopReplay.keptScan r`. -/
theorem extra_scan_fixed {r : RawTable} {h g : Hash}
    (leavesSame : ∀ q ∈ queryList (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.mixed r h)
        (Uniform2752.Reader.PlaceLayers.layerLeaves 0 3 0),
      _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.mixed r h q = _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.mixed r g q)
    (held : ∀ q, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.keptScan r h q → h q = g q) :
    _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.normalized r h = _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.normalized r g ∧
    _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.keptScan r h = _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.keptScan r g := by
  have hleaves := (queryList_and_eval_eq
    (Uniform2752.Reader.PlaceLayers.layerLeaves 0 3 0)
    (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.mixed r h) (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.mixed r g) leavesSame).2
  have hscan : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.scan r h = _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.scan r g := by
    unfold _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.scan
    rw [hleaves]
  have hrun := queryList_and_eval_eq (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.scan r h) h g held
  constructor
  · unfold _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.normalized
    rw [← hscan, hrun.2]
  · funext q
    unfold _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.keptScan
    rw [← hscan, hrun.1]

#print axioms local_checked
#print axioms focused_replace
#print axioms focusedFoot_same
#print axioms focusedFreeze_eq
#print axioms queryList_and_eval_eq
#print axioms extra_scan_fixed

end
end Uniform2752.Reader.FocusedFoot
