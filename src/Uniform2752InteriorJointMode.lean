import Uniform2752InteriorJointCarry
import Uniform2752InteriorJointCounts
import Uniform2752InteriorJointSievePrice

/-! JointMode2752. The source key determines the charged mode. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Bands.Boundary Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
noncomputable section

abbrev Src (p : Inputs) (b : ℕ) :=
  ChangeSource (p.stateAt (b+1)).1 (p.stateAt (b+1)).2

def opMode (j b d : ℕ) := if nextCode j b d = 0 then d else 0

theorem sourceMode (k : Fin 3) (q : ℕ) (c : Case) (a : Dated.Data)
    (b : ℕ) (hb : b < 11) (fi : FlagIn) (hf : fi ∈ (Dated.matrixBlock c a b).flags)
    {d : ℕ} {op : Op} {W : QFlags}
    (src : Src (Dated.inputs k q c a) b fi d op W) :
    (opMode c.2.2 b d,op) ∈ (0,fi.plain)::fi.locals ∧
      (d = 0 → op = fi.plain ∧ W = ((Dated.inputs k q c a).stateAt (b+1)).1) := by
  cases src with
  | plain => simp [opMode,nextZero]
  | @old d W h =>
    obtain ⟨_,ok⟩ := Dated.stateCodes k q c a (b+1) (by omega)
    obtain ⟨t,ht,slot⟩ := ok d (List.mem_map_of_mem h)
    have nz : d ≠ 0 := by unfold Dated.Slot at slot; omega
    rw [opMode,nextCode,decode slot,if_pos ht,if_neg nz]
    exact ⟨List.mem_cons_self,fun e => (nz e).elim⟩
  | @localOp d op h =>
    obtain ⟨l,hl,slot⟩ := (Dated.localKeys c a b fi hf).2 d (List.mem_map_of_mem h)
    have nz : d ≠ 0 := by unfold Dated.Slot at slot; omega
    rw [opMode,nextCode,decode slot,if_neg (by omega),if_pos rfl]
    exact ⟨List.mem_cons_of_mem _ h,fun e => (nz e).elim⟩

variable {k : Fin 3} {q : ℕ}

structure RowCost (S : Source k q) (c : Case) (phys : PhysicalRow)
    (b : ℕ) (s : State) (d : ℕ) (v : State → ℚ) : Prop where
  pos : ∀ x, 0 ≤ v x
  live : ∀ x, v x ≠ 0 → EdgeLive (supported S.family c) b s x
  paid : ∀ j m, (sidePair addr b rightBit v (mark b s) j m).Below
    (phys b (addr b s).flag (opMode c.2.2 b d) (index b s.2.2.1.val) j m)

theorem modeStep {S : Source k q} {c : Case} {phys : PhysicalRow}
    {b : ℕ} {s : State} {d : ℕ} {v : State → ℚ} {a : Dated.Data}
    (hb : b < 11) (fi : FlagIn) (hf : fi ∈ (Dated.matrixBlock c a b).flags)
    (ad : (addr b s).flag = fi.f) {op : Op} {W : QFlags}
    (src : Src (Dated.inputs k q c a) b fi d op W)
    (row : RowCost S c phys b s d v)
    (dest : ∀ x, v x ≠ 0 → (addr (b+1) x).change = nextCode c.2.2 b d) :
    Nonempty (PhysicalStep phys (Dated.inputs k q c a) addr b s.2.2.1.val fi op W v
      (mark b s)) := by
  refine edgeStep S c ad (sourceMode k q c a b hb fi hf src).1 row.pos ?_ row.live ?_
  · rw [← ad]
    exact row.paid
  · intro x hx
    rw [dest x hx]
    exact sourceRead k q c a b hb fi hf src

theorem ordinaryDate {S : Source k q} {c : Case} {phys : PhysicalRow}
    {b : ℕ} {s : State} {v : State → ℚ} {a : Dated.Data} {H : ℕ → ℕ → ℕ → ℚ}
    {g : Program State} (marks : g.mark b s = mark b s)
    (hb : b < 11) (ord : b ≠ c.2.2/4)
    (nd : ((Dated.matrixBlock c a b).flags.map FlagIn.f).Nodup)
    (fi : FlagIn) (hf : fi ∈ (Dated.matrixBlock c a b).flags)
    (ad : (addr b s).flag = fi.f) {op : Op} {W : QFlags}
    (src : Src (Dated.inputs k q c a) b fi (addr b s).change op W)
    (row : RowCost S c phys b s (addr b s).change v)
    (up : ∀ x, g.w b s x ≤ scale b s.2.2.1.val * v x) :
    PhysicalDate phys H (Dated.inputs k q c a) g addr b s := by
  have atB := Dated.atBlock k q c a (10-b) (by omega)
  rw [show 10-(10-b) = b by omega] at atB
  obtain ⟨step⟩ := modeStep hb fi hf ad src row
    (fun x hx => ordinaryCode S c b s x (row.live x hx) ord)
  rw [← marks] at step
  refine PhysicalDate.ordinary ?_ atB nd hf ?_ (Dated.uniqueCodes k q c a b hb fi hf) src
    (sourceMode k q c a b hb fi hf src).2 step up
  · rw [← ad]
    simp [addr,show b ≠ 11 by omega]
  · change decide (b = c.2.2/4) = false
    exact decide_eq_false ord

#print axioms sourceMode
#print axioms modeStep
#print axioms ordinaryDate
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
