import Uniform2752LargeSweepJoined
import Uniform2752LargeSweepHistory
import Uniform2752LargeSweepLag
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {X L : Type} [Fintype L] [DecidableEq X] [DecidableEq L]
open scoped Classical

/-- Transition from the end of a prescription to a later contact.
The site numbering and the physical dates are separate. -/
structure Leg where
  finish : ℕ
  start : ℕ
  src : ℕ
  dst : ℕ

def Leg.live (d : Leg) := d.finish < d.start

def Leg.mass (d : Leg) : ℚ :=
  if d.live then ((fiber d.src (d.start-d.finish) d.dst).card : ℚ) /
    2^(d.start-d.finish) else 0

def Leg.delta (d : Leg) : ℚ :=
  if d.live then (lagExtra d.src (d.start-d.finish) d.dst : ℚ)/2048 else 0

theorem Leg.bound (d : Leg) : d.mass ≤ 1/2048 + d.delta := by
  unfold mass delta
  split
  · exact lag_probability _ _ _
  · norm_num

theorem Leg.support (d : Leg) (h : d.delta ≠ 0) :
    d.finish < d.start ∧ d.start ≤ d.finish + 10 ∧
    (fiber d.src (d.start-d.finish) d.dst).Nonempty := by
  by_cases a : d.live
  · by_cases b : d.start-d.finish ≤ 10 ∧ (fiber d.src (d.start-d.finish) d.dst).Nonempty
    · exact ⟨a,by have := b.1; omega,b.2⟩
    · exact (h (by rw [delta,if_pos a,lagExtra,if_neg b]; simp)).elim
  · simp [delta,a] at h

/-- The fresh allowance includes initial prescriptions and exits.
After a visit the state supplies the transition from the latest site. -/
def lagVisit (y : X) (d : X → Leg) (fresh budget : L → ℚ)
    (hf : ∀ l, 0 ≤ fresh l) (cap : ∀ l, fresh l ≤ budget l)
    (one : ∀ l, 1/2048 ≤ budget l) : Visit L X where
  site := y
  cost s l := (s.val l).elim (fresh l) (fun x => (d x).mass)
  basic _ l := budget l
  base := ∑ l, budget l
  extra x := (d x).delta
  hc s l := by
    cases s.val l with
    | none => exact hf l
    | some x =>
      change 0 ≤ (d x).mass
      unfold Leg.mass
      split <;> positivity
  hb _ l := (hf l).trans (cap l)
  he x := by unfold Leg.delta; split <;> positivity
  pos := sum_nonneg fun l _ => (hf l).trans (cap l)
  total _ := le_rfl
  bound s l := by
    cases s.val l with
    | none => simpa using cap l
    | some x => exact (d x).bound.trans (add_le_add_left (one l) _)
variable {X L : Type} [Fintype L] [DecidableEq L] [DecidableEq X]
  {E : X → X → Prop} {b : X → ℚ} {e : X → X → ℚ} {R A : Finset X}

def processOfVisits {n : ℕ} (v : Fin n → Visit L X) (p : Fin n ≃ ↥(A ∪ R))
    (sites : ∀ i, (v i).site = (p i).val)
    (base : ∀ i, (v i).base ≤ b (p i).val)
    (edge : ∀ i x, (v i).extra x ≤ e x (p i).val)
    (eligible : ∀ i x, (v i).extra x ≠ 0 → x ∈ A ∧ E x (p i).val) :
    RecordProcess (History L X) L X E b e R A where
  n := n
  v i := (v i).record
  p := p
  stamp x := if h : x ∈ A ∪ R then (p.symm ⟨x,h⟩).val else 0
  s := History.blank
  t := 0
  order := by
    apply visits_order
    · intro j y h
      simp [History.blank] at h
    · intro i
      simp [sites]
  cap := visits_cap _ _
  base := base
  edge := edge
  eligible := eligible
variable {L X : Type} [Fintype L] [DecidableEq L] [DecidableEq X]
  {A R : Finset X} {n : ℕ}

def Leg.reachable (d : Leg) := d.finish < d.start ∧ d.start ≤ d.finish + 10 ∧
    (fiber d.src (d.start-d.finish) d.dst).Nonempty

def sourceLeg (A : Finset X) (d : X → X → Leg) (y x : X) : Leg :=
  if x ∈ A then d x y else ⟨0,0,0,0⟩

theorem source_delta (A : Finset X) (d : X → X → Leg) (y x : X) :
    (sourceLeg A d y x).delta = if x ∈ A then (d x y).delta else 0 := by
  by_cases hx : x ∈ A
  · simp [sourceLeg,hx]
  · simp [sourceLeg,hx,Leg.delta,Leg.live]

theorem Leg.nonneg (d : Leg) : 0 ≤ d.delta := by
  unfold delta
  split <;> positivity

def lagProcess (p : Fin n ≃ ↥(A ∪ R)) (d : X → X → Leg)
    (fresh budget : X → L → ℚ)
    (hf : ∀ y l, 0 ≤ fresh y l) (cap : ∀ y l, fresh y l ≤ budget y l)
    (one : ∀ y l, 1/2048 ≤ budget y l) :
    RecordProcess (History L X) L X (fun x y => (d x y).reachable)
      (fun y => ∑ l, budget y l) (fun x y => (d x y).delta) R A :=
  processOfVisits (fun i =>
    let y := (p i).val
    lagVisit y (sourceLeg A d y) (fresh y) (budget y) (hf y) (cap y) (one y))
    p (fun _ => rfl) (fun _ => le_rfl)
    (by
      intro i x
      change (sourceLeg A d (p i).val x).delta ≤ (d x (p i).val).delta
      rw [source_delta]
      split
      · exact le_rfl
      · exact Leg.nonneg _)
    (by
      intro i x h
      change (sourceLeg A d (p i).val x).delta ≠ 0 at h
      rw [source_delta] at h
      split at h
      next hx => exact ⟨hx,Leg.support _ h⟩
      next => contradiction)

#print axioms lagProcess
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
