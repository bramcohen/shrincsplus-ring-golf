import Uniform2752ReuseStopped

/-! 2,752 reuse draft: Lines.draw/nextDraw/moments/excessAt (binomial tail and excess of a collision count)
and a generic `envelope`. No 2,753 numeral; `S` of the original (Alias29.SearchCost.S, in a module that is
not on main) is a parameter `S`, and the cost function `cost z A B` is a parameter `c : ℕ → ℝ`. -/

section
-- NewBinomial
namespace Uniform2752.Reuse
open ShrincsGolfCandidate.Match Finset BigOperators
open scoped Classical
set_option autoImplicit false
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 540000
set_option maxRecDepth 4000

variable {R J : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  [Fintype J] [DecidableEq J]

def count (key : J) (e : ℕ → J) (h : J → R) (n : ℕ) :=
  ∑ i ∈ range n, if h key = h (e i) then 1 else 0

theorem draw (f : ℕ → ℝ) (y : R) (z : ℕ) :
    (𝔼 v : R, f (z + if y = v then 1 else 0)) =
      f z + (f (z+1) - f z) / Fintype.card R := by
  have one (v : R) : f (z + if y = v then 1 else 0) =
      f z + if v = y then f (z+1) - f z else 0 := by
    by_cases hv : v = y
    · simp [hv]
    · simp [hv,Ne.symm hv]
  simp_rw [one]
  rw [expect_add_distrib,Fintype.expect_const]
  rw [Fintype.expect_eq_sum_div_card]; simp

theorem nextDraw (key : J) (e : ℕ → J) (n : ℕ)
    (fresh : key ≠ e n) (new : ∀ i < n, e i ≠ e n) (f : ℕ → ℝ) :
    (𝔼 h : J → R, f (count key e h (n+1))) =
    (𝔼 h : J → R, f (count key e h n)) +
      ((𝔼 h : J → R, f (count key e h n + 1)) -
        (𝔼 h : J → R, f (count key e h n))) / Fintype.card R := by
  have eq (h : J → R) (v : R) :
      count key e (Function.update h (e n) v) (n+1) =
        count key e h n + if h key = v then 1 else 0 := by
    rw [count,sum_range_succ,Function.update_self,Function.update_of_ne fresh]
    refine congrArg (fun z => z + if h key = v then 1 else 0) ?_
    refine sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (new i (mem_range.mp hi))]
  rw [averageCell (e n)]
  simp_rw [eq,draw]
  simp only [expect_add_distrib,div_eq_mul_inv,← expect_mul,expect_sub_distrib]

/-- Tail probability and expected excess, computed together. -/
def tail (m : ℕ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => tail m n (k+1) + (tail m n k - tail m n (k+1)) / m
def excess (m : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, k => excess m n k + tail m n k / m

theorem moments (key : J) (e : ℕ → J) (n : ℕ)
    (unique : ∀ j < n, key ≠ e j ∧ ∀ i < j, e i ≠ e j) (k : ℕ) :
    (𝔼 h : J → R, if k ≤ count key e h n then (1:ℝ) else 0) = tail (Fintype.card R) n k ∧
    (𝔼 h : J → R, ((count key e h n - k : ℕ) : ℝ)) = excess (Fintype.card R) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [count,tail,excess]
  | succ n ih =>
    have u := unique n (by omega)
    have prev := ih (fun j hj => unique j (by omega))
    constructor
    · cases k with
      | zero => simp [tail]
      | succ k =>
        rw [nextDraw (R:=R) key e n u.1 u.2 (fun x => if k+1 ≤ x then 1 else 0)]
        simp only [Nat.add_le_add_iff_right,(prev (k+1)).1,(prev k).1,tail]
    · rw [nextDraw (R:=R) key e n u.1 u.2 (fun x => ((x-k:ℕ) : ℝ))]
      have shift (x : ℕ) : ((x+1-k:ℕ):ℝ) =
          ((x-k:ℕ):ℝ) + if k ≤ x then 1 else 0 := by
        split
        · rw [show x+1-k=x-k+1 by omega,Nat.cast_add,Nat.cast_one]
        · rw [show x+1-k=0 by omega,show x-k=0 by omega];simp
      simp_rw [shift]
      rw [expect_add_distrib,(prev k).2,(prev k).1,add_sub_cancel_left,excess]

variable {C : ℕ}
def opposite (s : ℕ) (hs : s < C+C) (j : ℕ) : Fin C ⊕ Fin C :=
  if hj : j < C then
    if s%2=0 then Sum.inr ⟨j,hj⟩ else Sum.inl ⟨j,hj⟩
  else fresh s hs

theorem excessAt (s : ℕ) (hs : s < C+C) (k : ℕ) :
    (𝔼 h : Tape C R, ((arrival h s - k : ℕ):ℝ)) =
      excess (Fintype.card R) ((s+1)/2) k := by
  have sameCount (h : Tape C R) :
      arrival h s = count (fresh s hs) (opposite s hs) h ((s+1)/2) := by
    have a := nowCell s hs h (h (fresh s hs))
    rw [Function.update_eq_self] at a
    rw [a]
    refine sum_congr rfl fun i hi => ?_
    have lt : i < C := by rw [mem_range] at hi; omega
    by_cases p : s%2=0 <;> simp [opposite,other,p,row,lt]
  simp_rw [sameCount]
  refine (moments (R:=R) _ _ _ ?_ k).2
  intro j hj
  have lt : j < C := by omega
  constructor
  · by_cases p : s%2=0 <;> simp [fresh,opposite,p,lt]
  · intro i hi
    have li : i < C := by omega
    by_cases p : s%2=0 <;> simp [opposite,p,li,lt] <;> omega

#print axioms moments
#print axioms excessAt
end
end Uniform2752.Reuse
end


section
-- generic line envelope
namespace Uniform2752.Reuse
open ShrincsGolfCandidate.Match Finset BigOperators
open scoped Classical
set_option autoImplicit false
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

/-- A line `(intercept + slope * p) / (S * scale)`; `S` is a parameter instead of `Alias29.SearchCost.S`. -/
structure Line where
  intercept : ℕ
  slope : ℕ
  scale : ℕ

def Line.f (S : ℕ) (l : Line) (p : ℝ) : ℝ := (l.intercept : ℝ) / ((S:ℝ)*l.scale) +
  ((l.slope : ℝ) / ((S:ℝ)*l.scale)) * p

def workload (C m b : ℕ) : ℝ := ∑ s ∈ range (C+C), excess m ((s+1)/2) b

theorem atleastTwo {C T : ℕ} (hc : 0 < C) (ht : 0 < T)
    {R : Type} [DecidableEq R] [Nonempty R] (h : Tape C R) : 2 ≤ reach h T := by
  change 1 < tauH same (left h) (right h) T
  rw [lt_tauH]
  constructor
  · simp only [left,right,List.length_map,List.length_range]; omega
  · have z : ∀ xs ys : List R, newp same xs ys 0 = [] := by
      intro xs ys; cases xs <;> simp [newp]
    rw [disc,z,List.append_nil,disc]
    exact ht

/-- Original `envelope` with the grid/majorant hypothesis made explicit:
`major` replaces `Line.majorant ... (grid_ok ...)` (needs Alias29SearchCost, absent on main)
and `c` replaces `cost z A B`. -/
theorem envelope {C m T b : ℕ} (S : ℕ) (hS : 0 < S) (hc : 0 < C) (ht : 0 < T) [NeZero m]
    (l : Line) (pos : 0 < l.scale) (c : ℕ → ℝ)
    (major : ∀ i, 2 ≤ i → i ≤ C+C → c i ≤ l.f S (pairs i)) :
    (𝔼 h : Tape C (Fin m), c (reach h T)) ≤
    l.f S ((m:ℝ) * (((T-1+b:ℕ):ℝ) + workload C m b)) := by
  let g := fun i => if 2 ≤ i then c i else 0
  have sp : (0:ℝ) < S := by exact_mod_cast hS
  have bound (i : ℕ) (hi : i ≤ C+C) : g i ≤ l.f S (pairs i) := by
    unfold g
    split
    · exact major _ (by assumption) (by omega)
    · unfold Line.f; positivity
  have e (h : Tape C (Fin m)) : c (reach h T) = g (reach h T) :=
    (if_pos (atleastTwo hc ht h)).symm
  simp_rw [e]
  unfold Line.f workload
  have hp : 0 < (l.scale:ℝ) := by exact_mod_cast pos
  refine tangent _ _ _ (by positivity) (by positivity) g same left right ht
    (fun _ => 0) (fun _ => by simp [left,right]) ?_ ?_
    (fun i => excess m ((i+1)/2) b) ?_
  · intro i hi; simpa [Line.f] using bound i hi
  · intro i hi
    simpa only [Fintype.card_fin,reach,arrival] using fairCell (R:=Fin m) T i hi
  · intro i hi
    simpa only [Fintype.card_fin,arrival,Nat.add_zero] using (excessAt (R:=Fin m) i hi b).le

/-- Directed constant check, `S` explicit. -/
def Line.bill (S : ℕ) (l : Line) (m T overhead out : ℕ) : Bool :=
  Nat.ble (l.intercept*S+l.slope*m*(T*S+overhead)) (out*l.scale*S)

theorem Line.paid {S : ℕ} (hS : 0 < S) {l : Line} (pos : 0 < l.scale) {C m T b overhead out : ℕ}
    (e : ((T-1+b:ℕ):ℝ) + workload C m b ≤ T + (overhead:ℝ)/S)
    (h : l.bill S m T overhead out = true) :
    l.f S ((m:ℝ) * (((T-1+b:ℕ):ℝ) + workload C m b)) ≤ (out:ℝ)/S := by
  have sp : (0:ℝ) < S := by exact_mod_cast hS
  have hp : 0 < (l.scale:ℝ) := by exact_mod_cast pos
  have r : l.intercept*S+l.slope*m*(T*S+overhead) ≤ out*l.scale*S :=
    Nat.le_of_ble_eq_true h
  have real : (l.intercept:ℝ)*S+l.slope*m*((T:ℝ)*S+overhead) ≤ (out:ℝ)*l.scale*S :=
    by exact_mod_cast r
  unfold Line.f
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg m)) (by positivity))).trans ?_
  field_simp
  linarith only [real]

#print axioms envelope
#print axioms Line.paid
end
end Uniform2752.Reuse
end
