import Uniform2752InteriorJointSchedule
import Uniform2752InteriorBandTracePay
import Uniform2752InteriorBandCoordinates
import Mathlib.Data.Fintype.Prod
import Uniform2752InteriorBandChangeCases
import Uniform2752InteriorBandProgramSound
import Uniform2752InteriorBandPhysicalStep

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

/-! InteriorHistory2752. Time is the path index. A change is carried only
between the first block and the block consuming that change. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
section

abbrev State := Fin 13 × Fin 8 × Fin 29 × Bool

theorem state_size : Fintype.card State = 6032 := by
  simp [State, Fintype.card_prod]

def goodEnd (s : State) : Prop :=
  s.1.val = 0 ∧ (s.2.1.val = 0 ∨ s.2.1.val = 4) ∧
    s.2.2.1.val ≤ 12 ∧ s.2.2.2 = false

def addr (b : ℕ) (s : State) : Address :=
  if b = 11 ∧ ¬goodEnd s then ⟨0,0,0⟩
  else ⟨s.1.val,s.2.1.val,s.2.2.1.val⟩

/-- At the last block read the bit on the incoming vertex.
Both late blocks use the bit of vertex 10. See InteriorTailMark2752. -/
def mark (b : ℕ) (s x : State) : Prop :=
  if b = 10 then s.2.2.2 = true else x.2.2.2 = true

theorem mark_early {b : ℕ} (hb : b < 9) (s x : State) :
    mark b s x ↔ x.2.2.2 = true := by
  rw [mark, if_neg (show b ≠ 10 by omega)]

open InteriorFoldRecur in
theorem mark_tail (v : Fin 11 → State) (s : State) :
    mark 10 (vert s v (9 : Fin 11).succ) (v 10) ↔ mark 9 (vert s v 9) (v 9) := by
  rw [vert, Fin.cons_succ] <;> exact Iff.rfl

theorem late_test (prev exits : ℕ) (h : exits ≤ 33) :
    let lo := if prev = 0 then 0 else 33
    (lo = 0 ∨ lo < exits) ↔ prev = 0 := by
  dsimp only
  split <;> omega

variable {k : Fin 3} {q : ℕ}

def sideBit (x : Desc k q) (b : ℕ) : ℕ :=
  if h : b < 9 then
    let quiet := if x.date.val / 4 = b then 2^(x.date.val % 4) else 0
    if (x.unresMask ⟨b, by omega⟩).val = quiet then 0 else 1
  else 0

def flag (x : Desc k q) : ℕ → Fin 8
  | 0 => 0
  | b+1 => ⟨(2 * (flag x b).val + sideBit x b) % 8, Nat.mod_lt _ (by decide)⟩

/-- Code 1+i frees slot j+1+i. A compulsory arrival stores its own date. -/
def change (x : Desc k q) (b : ℕ) : Fin 13 :=
  let j := x.date.val
  if j / 4 < b then
    match x.compulsoryArr with
    | some (t,_) =>
      if h : b ≤ t.val / 4 ∧ j < t.val ∧ t.val ≤ j+6 then
        ⟨6 + (t.val-j), by omega⟩
      else 0
    | none =>
      if h : 1 ≤ x.nearCase.val ∧ x.nearCase.val ≤ 6 ∧ b ≤ (j+x.nearCase.val)/4 then
        ⟨x.nearCase.val, by omega⟩
      else 0
  else 0

def admits (x : Desc k q) (c : Case) (b : ℕ) : Bool :=
  if h : b < 9 then
    let lo := lowerLimit selected k q c
    decide (lo = 0 ∨ lo + extra k ⟨b,h⟩ < exits9 x ⟨b,h⟩)
  else if b = 9 then decide (lowerLimit selected k q c = 0) else false

def trace (c : Case) (x : Desc k q) : Program.Trace State 11 :=
  ((0,0,x.blockCenters 0,false), fun b =>
    (change x (b.val+1), flag x (b.val+1), x.blockCenters b.succ, admits x c b.val))

theorem trace_tail (x : Desc k q) (c : Case) (s : State) :
    mark 9 s ((trace c x).2 9) ↔ lowerLimit selected k q c = 0 := by
  change decide (lowerLimit selected k q c = 0) = true ↔ _
  simp only [decide_eq_true_eq]

theorem trace_tail_clear (x : Desc k q) (c : Case) :
    ((trace c x).2 10).2.2.2 = false := rfl

theorem trace_marks (g : Program State) (hm : g.mark = mark) (x : Desc k q) (c : Case) :
    g.exitMarks (trace c x) (by decide) selected k q c (exits9 x) := by
  intro b hb
  rw [hm, mark_early b.isLt]
  change admits x c b.val = true
  simp only [admits, dif_pos b.isLt, decide_eq_true_eq]
  exact hb

#print axioms mark_early
#print axioms mark_tail
#print axioms late_test
#print axioms trace_tail
#print axioms trace_tail_clear
#print axioms state_size
#print axioms trace_marks
end

/-! The entering change is nonzero strictly after the first block
and up to and including the block consuming the change. The actual
branch can still be local when this interval is empty. -/
section

open InteriorFoldRecur

variable {k : Fin 3} {q : ℕ}

def pending (j t d b : ℕ) := if j/4 < b ∧ b ≤ t/4 then d else 0

theorem compulsory_code (x : Desc k q) {t : Fin 44} {l : Fin q}
    (forced : x.compulsoryArr = some (t,l))
    (lo : x.date.val < t.val) (hi : t.val ≤ x.date.val+6) (b : ℕ) :
    (change x b).val = pending x.date.val t.val (6+(t.val-x.date.val)) b := by
  simp only [change,forced,pending]
  split <;> (try split) <;> (try split) <;> first | rfl | omega

theorem released_code (x : Desc k q) {i : ℕ} (age : i ≤ 5)
    (free : x.compulsoryArr = none) (branch : x.nearCase.val = i+1) (b : ℕ) :
    (change x b).val = pending x.date.val (x.date.val+(i+1)) (i+1) b := by
  simp only [change,free,branch,pending]
  split <;> (try split) <;> (try split) <;> first | rfl | omega

theorem no_code (x : Desc k q) (plain : x.compulsoryArr = none)
    (noneFree : x.nearCase.val = 0 ∨ 6 < x.nearCase.val) (b : ℕ) :
    (change x b).val = 0 := by
  simp only [change,plain]
  split <;> (try split) <;> first | rfl | omega

theorem entering (j t d : ℕ) : pending j t d (j/4) = 0 := by simp [pending]

theorem same_block (j t d : ℕ) (localDate : j/4 = t/4) (b : ℕ) :
    pending j t d b = 0 := by
  exact if_neg (by omega)

theorem consume (j t d : ℕ) (later : j/4 < t/4) :
    pending j t d (t/4) = d ∧ pending j t d (t/4+1) = 0 := by
  exact ⟨if_pos ⟨later,Nat.le_refl _⟩,if_neg (by omega)⟩

theorem propagate (j t d b : ℕ) (after : j/4 < b) (before : b < t/4) :
    pending j t d b = d ∧ pending j t d (b+1) = d := by
  exact ⟨if_pos ⟨after,Nat.le_of_lt before⟩,if_pos ⟨by omega,before⟩⟩

theorem trace_vertex (x : Desc k q) (c : Case) (b : Fin 12) :
    let s := vert (trace c x).1 (trace c x).2 b
    s.1 = change x b.val ∧ s.2.1 = flag x b.val ∧ s.2.2.1 = x.blockCenters b := by
  refine Fin.cases ?_ (fun i => ?_) b
  · simp [vert,trace,change,flag]
  · simp only [vert,Fin.cons_succ]
    exact ⟨rfl,rfl,rfl⟩

#print axioms compulsory_code
#print axioms released_code
#print axioms no_code
#print axioms entering
#print axioms same_block
#print axioms consume
#print axioms propagate
#print axioms trace_vertex
end

/-! The trace-fiber obligation of InteriorHistory2752 and its connection
to the marked payment used by BandProof. -/
section

open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch

variable {k : Fin 3} {q : ℕ} (F : Family k q) (c : Case) (g : Program State)

def price (x : Desc k q) : ℚ := avg (fun a => avg (F.mass x a))

def fee (x : Desc k q) : ℚ := price F x * ((16 * 2^k.val : ℚ)^q * 2^200)

def FullPayment : Prop :=
  ∀ u : Program.Trace State 11,
    (∑ x ∈ F.toPaths.members selected c with trace c x = u, fee F x) ≤ g.product u

theorem marked_payment (hm : g.mark = mark) (full : FullPayment F c g)
    (u : Program.Trace State 11) :
    (∑ x ∈ F.toPaths.members selected c with trace c x = u, fee F x) ≤ g.charge u := by
  exact g.trace_pay (F.toPaths.members selected c) descKey selected k q c (by decide)
    (trace c) (fee F) exits9 (fun _ hx => (mem_filter.mp hx).2)
    (fun _ _ => rfl) (fun x _ => trace_marks g hm x c) full u

#print axioms marked_payment
end

/-! The terminal address correction is invisible on admissible
traces and on all row contributions with nonzero weight. -/
section

open Uniform2752InteriorBandTargets Uniform2752InteriorBandValue

variable {k : Fin 3} {q : ℕ}

theorem last_change (x : Desc k q) : (change x 11).val = 0 := by
  unfold change
  dsimp only
  split
  · split <;> split <;> first | rfl | omega
  · rfl

theorem quiet_flag (x : Desc k q) (n : ℕ) (late : 9 ≤ n) :
    (flag x (n+1)).val = 2 * (flag x n).val % 8 := by
  change (2 * (flag x n).val + sideBit x n) % 8 = _
  have side : sideBit x n = 0 := dif_neg (Nat.not_lt.mpr late)
  rw [side,Nat.add_zero]

theorem last_flag (x : Desc k q) : (flag x 11).val = 0 ∨ (flag x 11).val = 4 := by
  rw [quiet_flag x 10 (by decide),quiet_flag x 9 (by decide)]
  omega

theorem trace_end (x : Desc k q) (c : Case) (small : (x.blockCenters 11).val ≤ 12) :
    goodEnd ((trace c x).2 (Fin.last 10)) := by
  exact ⟨last_change x,last_flag x,small,rfl⟩

def raw (_ : ℕ) (s : State) : Address := ⟨s.1.val,s.2.1.val,s.2.2.1.val⟩

variable {w : State → ℚ} {b : ℕ}

theorem addr_live (support : b+1 = 11 → ∀ x, w x ≠ 0 → goodEnd x)
    {x : State} (nz : w x ≠ 0) : addr (b+1) x = raw (b+1) x :=
  if_neg (fun h => h.2 (support h.1 x nz))

theorem side_unchanged (support : b+1 = 11 → ∀ x, w x ≠ 0 → goodEnd x)
    (side : State → Bool) (admitAt : State → Prop) (j : ℕ) (m t : Bool) :
    sideCost addr b side w admitAt j m t = sideCost raw b side w admitAt j m t := by
  rw [sideCost,sideCost,sum_filter,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases nz : w x = 0
  · simp [nz]
  · simp only [bucket,addr_live support nz]

def terminal_step {phys : PhysicalRow} {p : Inputs} {c : ℕ} {fi : FlagIn} {op : Op}
    {W : QFlags} {admitAt : State → Prop}
    (support : b+1 = 11 → ∀ x, w x ≠ 0 → goodEnd x)
    (step : PhysicalStep phys p raw b c fi op W w admitAt) :
    PhysicalStep phys p addr b c fi op W w admitAt where
  mode := step.mode
  stored := step.stored
  side := step.side
  nn := step.nn
  cost j m := by
    unfold sidePair
    rw [side_unchanged support,side_unchanged support]
    exact step.cost j m
  link x nz := by
    rw [addr_live support nz]
    exact step.link x nz

#print axioms last_change
#print axioms quiet_flag
#print axioms last_flag
#print axioms trace_end
#print axioms addr_live
#print axioms side_unchanged
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
end
