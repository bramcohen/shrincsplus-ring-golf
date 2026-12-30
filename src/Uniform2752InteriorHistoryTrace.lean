import Uniform2752InteriorJointSchedule
import Uniform2752InteriorBandTracePay
import Uniform2752InteriorBandCoordinates
import Mathlib.Data.Fintype.Prod

/-! InteriorHistory2752. Time is the path index. A change is carried only
between the first block and the block consuming that change. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

abbrev State := Fin 13 × Fin 8 × Fin 29 × Bool

theorem state_size : Fintype.card State = 6032 := by
  simp [State, Fintype.card_prod]

def goodEnd (s : State) : Prop :=
  s.1.val = 0 ∧ (s.2.1.val = 0 ∨ s.2.1.val = 4) ∧
    s.2.2.1.val ≤ 12 ∧ s.2.2.2 = false

def addr (b : ℕ) (s : State) : Address :=
  if b = 11 ∧ ¬goodEnd s then ⟨0,0,0⟩
  else ⟨s.1.val,s.2.1.val,s.2.2.1.val⟩

def mark (b : ℕ) (_ x : State) : Prop := b < 9 ∧ x.2.2.2 = true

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
  else false

def trace (c : Case) (x : Desc k q) : Program.Trace State 11 :=
  ((0,0,x.blockCenters 0,false), fun b =>
    (change x (b.val+1), flag x (b.val+1), x.blockCenters b.succ, admits x c b.val))

theorem trace_marks (g : Program State) (hm : g.mark = mark) (x : Desc k q) (c : Case) :
    g.exitMarks (trace c x) (by decide) selected k q c (exits9 x) := by
  intro b hb
  rw [hm]
  refine ⟨b.isLt, ?_⟩
  change admits x c b.val = true
  simp only [admits, dif_pos b.isLt, decide_eq_true_eq]
  exact hb

#print axioms state_size
#print axioms trace_marks
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
