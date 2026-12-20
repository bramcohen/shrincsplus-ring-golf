import Uniform2754IncompleteRoleChord
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
open _root_.Uniform2754.IncompleteRows (Row Term Route rate chord)
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ}

structure Box (n : ℕ) where
  Q : Ticket → Prop
  H : Family n
  f : FrameOf
  g : ℤ
  D : Fin n → Option Spot
  weight : ℚ≥0

def Box.helpers (v : Box n) (k : Fin 3) (t : ℕ) :=
  history (held k v.f (t+11) v.g v.H v.D)

def Box.hits (v : Box n) (k : Fin 3) (t : ℕ) (z : Bucket n × Ticket) :=
  Event.regular k z.1 z.2 ∧ v.Q z.2 ∧ v.helpers k t z.1

def Box.mass (v : Box n) (k : Fin 3) (t : ℕ) : ℚ :=
  v.weight * probability v.Q * probability (v.helpers k t)

structure Visible (k : Fin 3) (t B : ℕ) (v : Box n) : Prop where
  vis : ∀ i, Exposed k (t+11) (v.H i)
  time : ∀ i,t+11+stamp v.D i≤46
  hj : ∀ i, stamp v.D i≤9
  ex : Exposed k t v.Q
  target : loose (B/4) v.Q
  helpers : ∀ i, loose (B/4) (v.H i)

theorem weightedCover {Ω ι : Type} [Fintype Ω] [Fintype ι] (E : Ω → Prop)
    (P : ι → Ω → Prop) (w : ι → ℚ≥0)
    (cover : ∀ z, E z → 1 ≤ ∑ i, (w i : ℚ) * Masks.ind (P i z)) :
    probability E ≤ ∑ i, (w i : ℚ) * probability (P i) := by
  unfold probability avg
  simp_rw [← mul_div_assoc,mul_sum]
  rw [←sum_div,sum_comm (s:=(univ : Finset ι))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun z _ => ?_
  by_cases h : E z
  · rw [show Masks.ind (E z) = 1 from if_pos h]
    exact cover z h
  rw [show Masks.ind (E z) = 0 from if_neg h]
  exact sum_nonneg fun i _ => by unfold Masks.ind; split <;> positivity

def PaysCut (A : Row t) (k : Fin 3) (n B : ℕ) :=
  Route.allowed t (.cut B) → 4 ≤ n → n ≤ 28 → ∀ X : Box n, Visible k t B X →
    probability (X.hits k t) ≤ probability X.Q * probability (X.helpers k t) * cutDot A B X.D

theorem paysOfFixed (A : Row t) (fixed : FixedSets A k n B) : PaysCut A k n B := by
  intro allowed lo hi X h
  exact physicalDot (f:=X.f) (g:=X.g) A X.D (rolesFromSets A k B hi fixed)
    allowed lo hi h.vis h.time h.hj h.ex h.target h.helpers

theorem billWithCut (A : Row t) (v : Term t) (route : v.route = .cut B)
    (lo : 4 ≤ n) (hi : n ≤ 28) (paid : PaysCut A k n B)
    {ι : Type} [Fintype ι] (X : ι → Box n) (vis : ∀ i, Visible k t B (X i))
    (E : Bucket n × Ticket → Prop) (C : ℚ)
    (cover : ∀ z, E z → 1 ≤ ∑ i, ((X i).weight : ℚ) * Masks.ind ((X i).hits k t z))
    (prices : ∀ r ≤ n, r ≠ 1 → ∑ i, (X i).mass k t * marksAt A.roots (X i).D r ≤
      C * (v.marks r : ℚ)) :
    probability E ≤ C * (A.dot n v : ℚ) := by
  have allowed := v.allowed
  rw [route] at allowed
  refine (weightedCover E (fun i => (X i).hits k t) (fun i => (X i).weight) cover).trans ?_
  refine le_trans (b:=∑ i, (X i).mass k t * cutDot A B (X i).D) (sum_le_sum ?_) ?_
  · intro i _
    have h := vis i
    have r := paid allowed lo hi (X i) h
    refine (mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ ((X i).weight : ℚ))).trans ?_
    unfold Box.mass Box.helpers
    exact le_of_eq (by ring)
  unfold cutDot _root_.Uniform2754.IncompleteRows.Row.dot
  rw [route]
  push_cast
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun r hr => ?_
  by_cases one : r = 1
  · subst r
    simp [rate,chord]
  simp_rw [mul_left_comm ((X _).mass k t) (rate A.windows A.roots A.rho n t r (.cut B) : ℚ)]
  rw [← mul_sum,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (prices r (Nat.le_of_lt_succ (mem_range.mp hr)) one) (by positivity)

theorem billOfBoxes (A : Row t) (v : Term t) (route : v.route = .cut B)
    (lo : 4 ≤ n) (hi : n ≤ 28) (fixed : FixedSets A k n B)
    {ι : Type} [Fintype ι] (X : ι → Box n) (vis : ∀ i, Visible k t B (X i))
    (E : Bucket n × Ticket → Prop) (C : ℚ)
    (cover : ∀ z, E z → 1 ≤ ∑ i, ((X i).weight : ℚ) * Masks.ind ((X i).hits k t z))
    (prices : ∀ r ≤ n, r ≠ 1 → ∑ i, (X i).mass k t * marksAt A.roots (X i).D r ≤
      C * (v.marks r : ℚ)) :
    probability E ≤ C * (A.dot n v : ℚ) := by
  exact billWithCut A v route lo hi (paysOfFixed A fixed) X vis E C cover prices

#print axioms billWithCut
#print axioms billOfBoxes
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
