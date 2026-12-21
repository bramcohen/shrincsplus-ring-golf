import Uniform2754IncompleteSideMixedTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout.Backward

namespace Geometric

def finish (a : Flags) := finishFee a + if a = ∅ then 1 else 0

def Covers (E : Finset ℕ) (p : ℚ) (f : Flags → ℚ) (d : ℕ → ℕ → ℚ) (g : Flags → ℚ) :=
  f ≤ g ∧ ∀ i, ∑ e ∈ E, p^e * d e i ≤ p^i * (g ∅ - f ∅)

variable {E : Finset ℕ} {p : ℚ} {f g : Flags → ℚ} {d : ℕ → ℕ → ℚ}
  {m : ℕ} {B : Spot → ℚ}

theorem terminal (hp : 0 < p) : Covers E p finishFee targetDegree finish := by
  constructor
  · intro a
    unfold finish
    exact le_add_of_nonneg_right (by split <;> norm_num)
  intro i
  simp only [targetDegree,finish,add_sub_cancel_left,mul_one,mul_ite,mul_zero]
  by_cases h : i ∈ E
  · simp [h]
  simpa [h] using pow_nonneg hp.le i

theorem Covers.step (h : Covers E p f d g) (hp : 0 < p) (hb : ∀ z, 0 ≤ B z)
    (z : Spot) : Covers E p (markStep m p B z f)
      (fun e => degreeStep m B z (d e)) (markStep m p B z g) := by
  refine ⟨flagOrder (atLevelNN m fun u => add_nonneg hp.le (hb u))
    (atLevelNN m (markedNN hp hb)) z h.1,?_⟩
  intro i
  by_cases age : m ≤ z.1
  · simp only [degreeStep,markStep,flagStep,atLevel,if_pos age,notMem_empty,if_false]
    have le := mul_le_mul_of_nonneg_left (h.1 (insert (edgeFlag z) ∅)) (markedNN hp hb z)
    simp only [mul_add,sum_add_distrib]
    have eq (e) : p^e * (B z * d e i) = B z * (p^e * d e i) := mul_left_comm _ _ _
    simp only [eq,←mul_sum]
    refine le_trans (add_le_add (h.2 (i+1)) (mul_le_mul_of_nonneg_left (h.2 i) (hb z))) ?_
    rw [pow_succ]
    have gain := mul_le_mul_of_nonneg_left le (pow_nonneg hp.le i)
    linarith only [gain]
  simp [degreeStep,markStep,flagStep,atLevel,age]

theorem Covers.replay (h : Covers E p f d g) (hp : 0 < p) (hb : ∀ z, 0 ≤ B z)
    (D : Cover.Band Spot) (S : Finset Spot) (gap stop : ℤ) (n : ℕ) (l r : ℤ) :
    Covers E p (scan D S gap stop (markStep m p B) f n l r)
      (fun e => scan D S gap stop (degreeStep m B) (d e) n l r)
      (scan D S gap stop (markStep m p B) g n l r) := by
  induction n generalizing l r with
  | zero =>
    by_cases e : r = stop
    · simpa only [scan,if_pos e] using h
    simp [Covers,scan,e]
  | succ n ih =>
    let T := S.filter (fun z => (D.side stop).reaches gap r z ∧ l < D.left z)
    have part (z : Spot) := Covers.step (m := m) (ih (r+gap) (D.right z)) hp hb z
    constructor
    · intro a
      rw [scan,scan]
      exact add_le_add (by split; exact h.1 a; exact le_rfl)
        (sum_le_sum fun z _ => (part z).1 a)
    intro i
    have base : (∑ e ∈ E, p^e * (if r = stop then d e i else 0)) ≤
        p^i * ((if r = stop then g ∅ else 0) - (if r = stop then f ∅ else 0)) := by
      by_cases e : r = stop
      · simpa only [if_pos e] using h.2 i
      simp [e]
    have rest := sum_le_sum (s := T) fun z _ => (part z).2 i
    rw [sum_comm] at rest
    simp only [scan,mul_add,sum_add_distrib,mul_sum]
    refine le_trans (add_le_add base rest) ?_
    simp only [mul_sub,sum_sub_distrib,mul_add,mul_sum,T]
    exact le_of_eq (by ring)

theorem paired (hp : 0 < p) (hb : ∀ z, 0 ≤ B z) (m q L : ℕ) (y : ℤ) (E : Finset ℕ) :
    let F := atLevel m (fun z => p+B z)
    let G := atLevel m (markedFee p B)
    bothFlags q L y F G finishFee + ∑ e ∈ E, p^e * bothDegrees m q L y B (targetDegree e) ≤
      bothFlags q L y F G finish := by
  have right := (terminal (E := E) hp).replay (m := m) hp hb
    (intervals.flip 2048) (slotsHere 1 11) L (2048-y-L) (q+2) (-1) 0
  have result := (right.replay (m := m) hp hb intervals (slotsHere 1 11)
    ((L:ℤ)-1) y (q+2) (-1) 0).2 0
  rw [pow_zero,one_mul] at result
  dsimp only
  simp only [bothFlags,bothDegrees,rightFlags,rightDegrees,scanFlags,scanDegrees]
  rw [add_comm]
  exact le_sub_iff_add_le.mp result

theorem combined {L h c : ℕ} {b : Threshold} (nb : ∀ y i z, 0 ≤ b y i z)
    (hp : 0 < p) (m q : ℕ) (E : Finset ℕ) :
    startFlags m q L h c b p + ∑ e ∈ E, p^e * startDegrees m q L h c e b ≤
      ∑ y ∈ Icc (0:ℤ) (2048-L), bothFlags q L y
        (atLevel m (fun z => p + siteBound L h c (b y) y z))
        (atLevel m (markedFee p (siteBound L h c (b y) y))) finish := by
  unfold startFlags startDegrees
  simp only [mul_sum]
  rw [sum_comm (s := E),←sum_add_distrib]
  exact sum_le_sum fun y _ => paired hp (B := siteBound L h c (b y) y)
    (fun _ => Grouped.ceilingNN _ (nb y) _ _) m q L y E

#print axioms combined
end Geometric
end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
