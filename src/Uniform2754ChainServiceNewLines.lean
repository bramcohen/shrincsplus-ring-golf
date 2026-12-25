import Uniform2754ChainServiceNewStopped
import Alias29PortCostSound

section
-- NewBinomial
namespace Uniform2753.Service.Fee
open ShrincsGolfCandidate.Match Finset BigOperators
open scoped Classical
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
end Uniform2753.Service.Fee
end

section
-- NewLines
namespace Uniform2753.Service.Fee
open ShrincsGolfCandidate.Match Finset BigOperators
open Alias29.SearchCost (S S_pos Pl Sq Ky grid grid_ok cost)
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

structure Line where
  intercept : ℕ
  slope : ℕ
  scale : ℕ

def Line.check (l : Line) : Pl → Bool
  | .nil => true
  | .cons p g t => Nat.ble (g*l.scale) (l.intercept+p*l.slope) && l.check t

def Line.f (l : Line) (p : ℝ) := l.intercept / ((S:ℝ)*l.scale) +
  (l.slope / ((S:ℝ)*l.scale)) * p

theorem Line.majorant (l : Line) (pos : 0 < l.scale) {E : ℕ} {g : ℕ → ℝ}
    {q : Pl} {n : ℕ} (sq : Sq Nat.mul E g n q) (test : l.check q = true) :
    ∀ i, n ≤ i → i ≤ E → g i ≤ l.f (pairs i) := by
  induction q generalizing n with
  | nil => rw [Sq] at sq; intro i a b; omega
  | cons p y t ih =>
    rw [Sq] at sq
    rw [check,Bool.and_eq_true] at test
    intro i a b
    rcases a.eq_or_lt with eq | lt
    · subst i
      have ep : p = pairs n := sq.2.1
      have r : y*l.scale ≤ l.intercept+p*l.slope := Nat.le_of_ble_eq_true test.1
      have er : (y:ℝ)*l.scale ≤ (l.intercept:ℝ)+(p:ℝ)*l.slope := by exact_mod_cast r
      have sp := S_pos
      have hp : 0 < (l.scale:ℝ) := by positivity
      rw [ep] at er
      unfold f
      rw [div_mul_eq_mul_div,←add_div,le_div_iff₀ (by positivity)]
      rw [←mul_assoc,mul_comm (l.slope:ℝ)]
      exact (mul_le_mul_of_nonneg_right sq.2.2.1 hp.le).trans er
    · exact ih sq.2.2.2 test.2 i lt b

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

theorem envelope {C m T b : ℕ} (hc : 0 < C) (ht : 0 < T) [NeZero m]
    (l : Line) (pos : 0 < l.scale) {z : ℝ} {zn : ℕ} (hz : 0 ≤ z) (hzn : z*S ≤ zn)
    {A B : List ℕ} (ha : C < A.length) (hb : C < B.length)
    (ok : l.check (grid Nat.mul zn C A B) = true) :
    (𝔼 h : Tape C (Fin m), cost z A B (reach h T)) ≤
    l.f ((m:ℝ) * (((T-1+b:ℕ):ℝ) + workload C m b)) := by
  let g := fun i => if 2 ≤ i then cost z A B i else 0
  have sp := S_pos
  have a := l.majorant pos (grid_ok Nat.mul hz hzn hc ha hb) ok
  have bound (i : ℕ) (hi : i ≤ C+C) : g i ≤ l.f (pairs i) := by
    unfold g
    split
    · exact a _ (by assumption) (by omega)
    · unfold Line.f; positivity
  have e (h : Tape C (Fin m)) : cost z A B (reach h T) = g (reach h T) :=
    (if_pos (atleastTwo hc ht h)).symm
  simp_rw [e]
  unfold Line.f workload
  refine tangent _ _ _ (by positivity) (by positivity) g same left right ht
    (fun _ => 0) (fun _ => by simp [left,right]) ?_ ?_
    (fun i => excess m ((i+1)/2) b) ?_
  · intro i hi; simpa [Line.f] using bound i hi
  · intro i hi
    simpa only [Fintype.card_fin,reach,arrival] using fairCell (R:=Fin m) T i hi
  · intro i hi
    simpa only [Fintype.card_fin,arrival,Nat.add_zero] using (excessAt (R:=Fin m) i hi b).le

/-- The same directed constant is shared across every target of a given modulus. -/
def Line.bill (l : Line) (m T overhead out : ℕ) : Bool :=
  Nat.ble (l.intercept*S+l.slope*m*(T*S+overhead)) (out*l.scale*S)

theorem Line.paid {l : Line} (pos : 0 < l.scale) {C m T b overhead out : ℕ}
    (e : ((T-1+b:ℕ):ℝ) + workload C m b ≤ T + (overhead:ℝ)/S)
    (h : l.bill m T overhead out = true) :
    l.f ((m:ℝ) * (((T-1+b:ℕ):ℝ) + workload C m b)) ≤ (out:ℝ)/S := by
  have sp := S_pos
  have hp : 0 < (l.scale:ℝ) := by positivity
  have r : l.intercept*S+l.slope*m*(T*S+overhead) ≤ out*l.scale*S :=
    Nat.le_of_ble_eq_true h
  have real : (l.intercept:ℝ)*S+l.slope*m*((T:ℝ)*S+overhead) ≤ (out:ℝ)*l.scale*S :=
    by exact_mod_cast r
  unfold f
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg m)) (by positivity))).trans ?_
  field_simp
  linarith only [real]
#print axioms Line.majorant
#print axioms envelope
#print axioms Line.paid
end
end Uniform2753.Service.Fee
end
