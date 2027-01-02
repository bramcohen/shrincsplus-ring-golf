import Alias29ContactsBits
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Field.Rat
import Uniform2752LargeSweepJoined
import Uniform2752LargeSweepHistory
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
noncomputable section
set_option autoImplicit false
open Finset
/-- The extra numerator beyond a base of one. There is no excess on
an impossible transition or after ten turns. Use only at positive lag. -/
def lagExtra (x n y : ℕ) : ℕ :=
  if n ≤ 10 ∧ (fiber x n y).Nonempty then 2^(11-n)-1 else 0

theorem lag_bound (x n y : ℕ) :
    (fiber x n y).card * 2048 ≤ (1 + lagExtra x n y) * 2^n := by
  by_cases late : 11 ≤ n
  · have h := (Nat.mul_le_mul_right (2^11) (fiberCap x n y)).trans
      (ceilingPower late le_rfl)
    simpa [lagExtra,show ¬ n ≤ 10 by omega] using h
  by_cases reach : (fiber x n y).Nonempty
  · have low : n ≤ 10 := by omega
    have single : (fiber x n y).card ≤ 1 := by
      have h := (Nat.mul_le_mul_right (2^n) (fiberCap x n y)).trans
        (ceilingPower (le_refl n) (by omega))
      exact Nat.le_of_mul_le_mul_right (by simpa only [one_mul] using h)
        (by positivity : 0 < (2:ℕ)^n)
    have shift : 1 + (2^(11-n)-1) = (2:ℕ)^(11-n) := by
      have : 0 < (2:ℕ)^(11-n) := by positivity
      omega
    rw [lagExtra,if_pos ⟨low,reach⟩,shift]
    rw [← pow_add,Nat.sub_add_cancel (by omega : n ≤ 11)]
    omega
  · simp [not_nonempty_iff_eq_empty.mp reach]

theorem lag_probability (x n y : ℕ) :
    ((fiber x n y).card : ℚ) / 2^n ≤ 1/2048 + (lagExtra x n y : ℚ)/2048 := by
  rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast lag_bound x n y
end
noncomputable section
set_option autoImplicit false
open Finset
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

theorem Leg.nonneg (d : Leg) : 0 ≤ d.delta := by
  unfold delta
  split <;> positivity

def terminalPay (R : Finset X) (d : X → Leg) (z : Option X) :=
  z.elim 0 (fun x => if x ∈ R then (d x).delta else 0)

theorem terminal_total (s : History L X) (R : Finset X) (d : X → Leg) :
    ∑ l, terminalPay R d (s.val l) ≤ ∑ x ∈ R, (d x).delta := by
  have expand (l : L) : terminalPay R d (s.val l) =
      ∑ x ∈ R, if s.val l = some x then (d x).delta else 0 := by
    cases s.val l with
    | none => simp [terminalPay]
    | some y => simp [terminalPay]
  simp_rw [expand]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  by_cases hit : ∃ l, s.val l = some x
  · obtain ⟨l,hl⟩ := hit
    rw [sum_eq_single_of_mem l (mem_univ l)]
    · simp [hl]
    · intro j _ ne
      exact if_neg (fun h => ne (s.property j l x h hl))
  · push Not at hit
    simpa [hit] using (d x).nonneg

/-- Every previously visited site, including terminal sites, supplies
its actual transition. Only an active source contributes a matching
edge. An exit from R is paid by the label currently holding it. -/
def lagVisit (A R : Finset X) (y : X) (d : X → Leg) (fresh budget : L → ℚ)
    (hf : ∀ l, 0 ≤ fresh l) (cap : ∀ l, fresh l ≤ budget l)
    (one : ∀ l, 1/2048 ≤ budget l) : Visit L X where
  site := y
  cost s l := (s.val l).elim (fresh l) (fun x => if x ∈ A ∪ R then (d x).mass else 0)
  basic s l := budget l + terminalPay R d (s.val l)
  base := (∑ l, budget l) + ∑ x ∈ R, (d x).delta
  extra x := if x ∈ A then (d x).delta else 0
  hc s l := by
    cases s.val l with
    | none => exact hf l
    | some x =>
      change 0 ≤ if x ∈ A ∪ R then (d x).mass else 0
      unfold Leg.mass
      split_ifs <;> positivity
  hb s l := by
    refine add_nonneg ((hf l).trans (cap l)) ?_
    cases s.val l with
    | none => exact le_rfl
    | some x =>
      change 0 ≤ if x ∈ R then (d x).delta else 0
      split
      · exact Leg.nonneg _
      · exact le_rfl
  he x := by split; exact Leg.nonneg _; exact le_rfl
  pos := add_nonneg (sum_nonneg fun l _ => (hf l).trans (cap l))
    (sum_nonneg fun x _ => (d x).nonneg)
  total s := by
    rw [sum_add_distrib]
    exact add_le_add le_rfl (terminal_total s R d)
  bound s l := by
    cases s.val l with
    | none => simpa [terminalPay] using cap l
    | some x =>
      have step := (d x).bound.trans (add_le_add_left (one l) (d x).delta)
      have hz := (d x).nonneg
      have hb := (hf l).trans (cap l)
      by_cases a : x ∈ A <;> by_cases r : x ∈ R <;>
        simp [a,r,terminalPay] <;> linarith

theorem terminal_mass (A R : Finset X) (y : X) (d : X → Leg) (fresh budget : L → ℚ)
    (hf : ∀ l, 0 ≤ fresh l) (cap : ∀ l, fresh l ≤ budget l)
    (one : ∀ l, 1/2048 ≤ budget l) (s : History L X) (l : L) (x : X)
    (hx : x ∈ R) (held : s.val l = some x) :
    (lagVisit A R y d fresh budget hf cap one).cost s l = (d x).mass := by
  simp [lagVisit,held,hx]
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
def Leg.reachable (d : Leg) := d.finish < d.start ∧ d.start ≤ d.finish + 10 ∧
    (fiber d.src (d.start-d.finish) d.dst).Nonempty
/-- These indices distinguish an early root from a terminal contact
even when their physical dates or coordinates coincide. -/
inductive SlotKind where
  | early (t : Fin 36)
  | arrival (s : ℕ)
  | late (s : ℕ)

def SlotKind.index : SlotKind → ℕ
  | .early t => 2*t.val+1
  | .arrival s => 2*(s-9)
  | .late s => 72+s

def SlotKind.source : SlotKind → Prop
  | .early _ => True
  | _ => False

def SlotKind.ordinary : SlotKind → Prop
  | .late _ => False
  | _ => True

def SlotKind.timed : SlotKind → ℕ → Prop
  | .early t, s => s ≤ t.val+9
  | .arrival a, s => s = a
  | .late _, _ => True

def lagProcess {n : ℕ} (kind : X → SlotKind) (active : ∀ x ∈ A, (kind x).source)
    (p : Fin n ≃ ↥(A ∪ R)) (d : X → X → Leg)
    (fresh budget : X → L → ℚ)
    (hf : ∀ y l, 0 ≤ fresh y l) (cap : ∀ y l, fresh y l ≤ budget y l)
    (one : ∀ y l, 1/2048 ≤ budget y l) :
    RecordProcess (History L X) L X (fun x y => (kind x).source ∧ (d x y).reachable)
      (fun y => (∑ l, budget y l) + ∑ x ∈ R, (d x y).delta) (fun x y => (d x y).delta) R A :=
  processOfVisits (fun i =>
    let y := (p i).val
    lagVisit A R y (fun x => d x y) (fresh y) (budget y) (hf y) (cap y) (one y))
    p (fun _ => rfl) (fun _ => le_rfl)
    (by
      intro i x
      change (if x ∈ A then (d x (p i).val).delta else 0) ≤ (d x (p i).val).delta
      split
      · exact le_rfl
      · exact Leg.nonneg _)
    (by
      intro i x h
      change (if x ∈ A then (d x (p i).val).delta else 0) ≠ 0 at h
      split at h
      next hx => exact ⟨hx,active x hx,Leg.support _ h⟩
      next => contradiction)
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
