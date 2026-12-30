import Uniform2752InteriorJ3Term
import Uniform2752InteriorJ3Levels

/-! One stage `k` of a profile `(m, g, c)` at level row `h`: the packed term over
the rates of the stage's interval `[lo, hi)`. `stageRow_eq`: on `some`, each lane
is the reference row value `atRow` at stage `k` inside the interval, zero outside. -/

namespace Uniform2752InteriorJ3
open Uniform2752InteriorBandSieveUpperRef Finset

/-- List forms of the products, for the kernel. -/
def paL (i k l : Nat) : Nat := (List.range l).foldl (fun a j => a * ((i + j + 1) * (k - j) * 1024)) 1
def qbL (d l : Nat) : Nat := (List.range l).foldl (fun a j => a * ((j + 1) * d)) 1
def cprod (c : Int) (k : Nat) : Nat := (List.range k).foldl (fun a (j : Nat) => a * (c - 8 * (j : Int)).toNat) 1

theorem foldl_prod (f : Nat → Nat) : ∀ l, (List.range l).foldl (fun a j => a * f j) 1 = ∏ j ∈ range l, f j := by
  intro l
  induction l with
  | zero => rfl
  | succ l ih => rw [List.range_succ, List.foldl_append, ih, prod_range_succ]; rfl

theorem paL_eq (i k l : Nat) : paL i k l = pa i k l := foldl_prod _ l
theorem qbL_eq (d l : Nat) : qbL d l = qb d l := foldl_prod _ l
theorem cprod_eq (c : Int) (k : Nat) : cprod c k = ∏ j ∈ range k, (c - 8 * j).toNat := by
  unfold cprod; exact foldl_prod _ k

/-- The reference value at row `h` of stage `k` at rate `r`. -/
def refRow (i m g : Nat) (c : Int) (k r h : Nat) : Nat :=
  atRow i k (max 1 (4 * g * T)) (falling r (m + k) * (12 * g) ^ k) (B ^ (m + k) * ∏ j ∈ range k, (c - 8 * j).toNat) h

/-- The packed value of stage `k` at row `h`. -/
def stageRow (W V : Nat) (menu R : List Nat) (i m g : Nat) (c : Int) (k lo hi h : Nat) : Option Nat :=
  let d := max 1 (4 * g * T)
  let t := m + k
  if hi ≤ lo ∨ hi ≤ t then some 0 else
  let A0 := (12 * g) ^ k
  let Zb := B ^ t * cprod c k
  if h < CUT then
    (if i ≤ h ∧ h - i ≤ k then pterm W V menu R (A0 * paL i k (h - i) * SCALE) (Zb * qbL d (h - i)) lo hi t
     else some 0)
  else if i + k < CUT then some 0
  else
    let l := lSearch i k d k (CUT - i)
    pterm W V menu R (A0 * paL i k l * SCALE) (Zb * qbL d l) lo hi t

theorem falling_zero (r : Nat) : ∀ t, r < t → falling r t = 0 := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro h
    rw [falling]
    rcases Nat.lt_or_ge r t with h' | h'
    · rw [ih h', Nat.zero_mul]
    · have : r = t := by omega
      subst this; simp

theorem lv_zero (i k d den l : Nat) : lv i k d 0 den l = 0 := by
  unfold lv; rw [Nat.zero_mul, Nat.zero_mul, ceildiv_zero]

theorem atRow_zero (i k d den h : Nat) : atRow i k d 0 den h = 0 := by
  unfold atRow; split_ifs <;> simp [lv_zero]

theorem refRow_zero (i m g : Nat) (c : Int) (k r h : Nat) (hr : r < m + k) : refRow i m g c k r h = 0 := by
  unfold refRow; rw [falling_zero r _ hr, Nat.zero_mul, atRow_zero]

theorem ceil_lv (i k d : Nat) (g m r : Nat) (Zb l : Nat) :
    ceildiv ((12 * g) ^ k * pa i k l * SCALE * falling r m) (Zb * qb d l) =
      lv i k d (falling r m * (12 * g) ^ k) Zb l := by
  unfold lv; congr 1; ring

/-- The lanes of a stage row. -/
theorem stageRow_eq (W V : Nat) (hW : 0 < W) (menu R : List Nat) (i m g : Nat) (c : Int) (k lo hi h P : Nat)
    (e : stageRow W V menu R i m g c k lo hi h = some P) :
    P = pk W (R.map fun r => if lo ≤ r ∧ r < hi then refRow i m g c k r h else 0) ∧
      ∀ r ∈ R, (if lo ≤ r ∧ r < hi then refRow i m g c k r h else 0) < 2 ^ V := by
  have pos : (0 : Nat) < 2 ^ V := by positivity
  -- the zero case: every lane is zero
  have zero : (∀ r ∈ R, (if lo ≤ r ∧ r < hi then refRow i m g c k r h else 0) = 0) → P = 0 →
      P = pk W (R.map fun r => if lo ≤ r ∧ r < hi then refRow i m g c k r h else 0) ∧
        ∀ r ∈ R, (if lo ≤ r ∧ r < hi then refRow i m g c k r h else 0) < 2 ^ V := by
    intro hz hP
    refine ⟨?_, fun r hr => by rw [hz r hr]; exact pos⟩
    rw [hP]; symm; apply pk_zeros
    intro y hy; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy; exact hz r hr
  -- the term case: lanes are ceilings of the masked factorials
  have term : ∀ l, (∀ r, refRow i m g c k r h = lv i k (max 1 (4 * g * T))
        (falling r (m + k) * (12 * g) ^ k) (B ^ (m + k) * ∏ j ∈ range k, (c - 8 * j).toNat) l) →
      pterm W V menu R ((12 * g) ^ k * paL i k l * SCALE)
        (B ^ (m + k) * cprod c k * qbL (max 1 (4 * g * T)) l) lo hi (m + k) = some P →
      P = pk W (R.map fun r => if lo ≤ r ∧ r < hi then refRow i m g c k r h else 0) ∧
        ∀ r ∈ R, (if lo ≤ r ∧ r < hi then refRow i m g c k r h else 0) < 2 ^ V := by
    intro l hrow hp
    obtain ⟨e1, e2⟩ := pterm_eq W V menu R _ _ lo hi (m + k) P hp hW
    have lane : ∀ r, ceildiv ((12 * g) ^ k * paL i k l * SCALE *
        (if lo ≤ r ∧ r < hi then falling r (m + k) else 0))
          (B ^ (m + k) * cprod c k * qbL (max 1 (4 * g * T)) l) =
        (if lo ≤ r ∧ r < hi then refRow i m g c k r h else 0) := by
      intro r
      split_ifs
      · rw [hrow, paL_eq, cprod_eq, qbL_eq, ceil_lv]
      · rw [Nat.mul_zero, ceildiv_zero]
    constructor
    · rw [e1]; congr 1; unfold masked; rw [List.map_map]
      apply List.map_congr_left; intro r _; exact lane r
    · intro r hr; rw [← lane r]; apply e2; unfold masked; exact List.mem_map.mpr ⟨r, hr, rfl⟩
  unfold stageRow at e
  simp only at e
  split_ifs at e with h1 h2 h3 h4
  · cases e
    refine zero (fun r _ => ?_) rfl
    split_ifs with hin
    · exact refRow_zero i m g c k r h (by omega)
    · rfl
  · exact term (h - i) (fun r => by unfold refRow atRow; rw [if_pos h2, if_pos h3]) e
  · cases e
    refine zero (fun r _ => ?_) rfl
    split_ifs
    · unfold refRow atRow; rw [if_pos h2, if_neg h3]
    · rfl
  · cases e
    refine zero (fun r _ => ?_) rfl
    split_ifs
    · unfold refRow atRow; rw [if_neg h2, if_pos h4]
    · rfl
  · exact term _ (fun r => by unfold refRow atRow; rw [if_neg h2, if_neg h4]) e

end Uniform2752InteriorJ3
