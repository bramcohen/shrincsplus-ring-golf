import Uniform2754ChainMask
import Mathlib.Tactic.IntervalCases

/-! Ordinary (mask zero) routes in uniform2754_chain_profiles.py.
Duration zero marks the surviving center. A threshold is shared by all
routes, and each route tests one whole rank via ChainMask.column. -/
namespace Uniform2754.ChainCount
open Finset Uniform2754.ChainMask
open scoped Classical
noncomputable section

structure Term where
  lo : ℕ
  hi : ℕ
  visit : ℕ
  copies : ℕ
  duration : ℕ
  deriving DecidableEq

def route (x : Term) : Route where
  test := univ.filter fun i => x.lo ≤ i.val ∧ i.val < x.hi
  auto := univ.filter fun i => x.visit = i.val

/-- A center starts at zero. An entrant at slot i starts following at i+1. -/
def streak (l j : ℕ) : Term :=
  ⟨l, j, j, (if j = 4 then 2^l else 8 * 2^l / 2^j) / (if l = 0 then 1 else 2),
    if j = 4 then 0 else if j = 0 then 1 else 2⟩

def center := (List.range 5).map (streak 0)

def slot (i : ℕ) : List Term :=
  ⟨0,0,i,8,if i = 0 then 1 else 2⟩ :: ⟨i,i+1,4,8,if i < 2 then 1 else 2⟩ ::
    ((List.range 5).filter fun j => decide (i < j)).map (streak (i+1))

def entrants (start : ℕ) :=
  ((List.range 4).filter fun i => decide (start ≤ i)).flatMap slot

variable {R : Type} [Fintype R] (cap : ℕ) (digit : R → Quad)

def eval (t : Quad) (live : Bool) (L : List Term) : ℕ :=
  (L.map fun x => if decide (x.duration = 0) = live then
    column cap digit (route x) t * x.copies else 0).sum

def centerStop (t : Quad) := eval cap digit t false center
def centerFollow (t : Quad) := eval cap digit t true center
def enterStop (start : ℕ) (t : Quad) := eval cap digit t false (entrants start)
def enterFollow (start : ℕ) (t : Quad) := eval cap digit t true (entrants start)
def slotStop (i : Fin 4) (t : Quad) := eval cap digit t false (slot i.val)
def slotFollow (i : Fin 4) (t : Quad) := eval cap digit t true (slot i.val)

theorem eval_append (t : Quad) (live : Bool) (L M : List Term) :
    eval cap digit t live (L ++ M) = eval cap digit t live L + eval cap digit t live M := by
  simp [eval]

theorem basis (start : ℕ) (t : Quad) (live : Bool) :
    eval cap digit t live (entrants start) =
      (((List.range 4).filter fun i => decide (start ≤ i)).map fun i =>
        eval cap digit t live (slot i)).sum := by
  unfold entrants
  generalize (List.range 4).filter _ = L
  induction L with
  | nil => simp [eval]
  | cons i L ih => simp only [List.flatMap_cons, eval_append, ih, List.map_cons, List.sum_cons]

def mass (d : ℕ) (L : List Term) :=
  (L.map fun x => if x.duration = d then x.copies else 0).sum

def profile (L : List Term) := (mass 1 L, mass 2 L, mass 0 L)

theorem profiles :
    profile center = (8,7,1) ∧
    profile (slot 0) = (16,7,1) ∧ profile (slot 1) = (8,14,2) ∧
    profile (slot 2) = (0,20,4) ∧ profile (slot 3) = (0,16,8) ∧
    profile (slot 0 ++ slot 1) = (24,21,3) ∧
    profile (entrants 2) = (0,36,12) ∧ profile (entrants 0) = (24,57,15) := by
  decide +kernel

theorem column_top (hc : ∀ z i, digit z i ≤ cap) (a : Route) :
    column cap digit a (top cap) = Fintype.card R := by
  simp [column, lookup_eq cap digit hc, ChainMask.count, top, hc]

def units (live : Bool) (L : List Term) :=
  (L.map fun x => if decide (x.duration = 0) = live then x.copies else 0).sum

theorem eval_top (hc : ∀ z i, digit z i ≤ cap) (live : Bool) (L : List Term) :
    eval cap digit (top cap) live L = Fintype.card R * units live L := by
  induction L with
  | nil => simp [eval, units]
  | cons x L ih =>
    unfold eval units at *
    simp only [List.map_cons, List.sum_cons, mul_add, ih]
    rw [column_top cap digit hc]
    split <;> simp

theorem center_top (hc : ∀ z i, digit z i ≤ cap) :
    centerStop cap digit (top cap) = Fintype.card R * 15 ∧
    centerFollow cap digit (top cap) = Fintype.card R := by
  simp only [centerStop, centerFollow, eval_top cap digit hc,
    show units false center = 15 by decide +kernel,
    show units true center = 1 by decide +kernel, mul_one, and_self]

theorem enter_top (hc : ∀ z i, digit z i ≤ cap) (s : ℕ) (hs : s ≤ 4) :
    enterStop cap digit s (top cap) + enterFollow cap digit s (top cap) =
      Fintype.card R * (24 * (4-s)) ∧
    enterFollow cap digit s (top cap) = Fintype.card R * (16-2^s) := by
  have h : units false (entrants s) + units true (entrants s) = 24*(4-s) ∧
      units true (entrants s) = 16-2^s := by
    interval_cases s <;> decide +kernel
  unfold enterStop enterFollow
  rw [eval_top cap digit hc, eval_top cap digit hc, ← mul_add, h.1, h.2]
  exact ⟨rfl,rfl⟩

end
end Uniform2754.ChainCount
