import Uniform2754IncompleteWaveMass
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
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteRows (Roots Row Route)
variable {B : ℕ} {k : Fin 3} {u s L : Finset (Fin n)} {e : Shape n}

def turnsFee (s : Finset (Fin n)) (e : Shape n) : ℚ :=
  (1 / 2^e.1.length : ℚ) * bits e s

/-- The unmarked comparison can split each shape's probability across
several choices of the late first positions. -/
structure Allocation (k : Fin 3) (B : ℕ) (s : Finset (Fin n)) where
  weight : Finset (Fin n) → Shape n → ℚ
  nn : ∀ L ⊆ s, ∀ e ∈ inventory B s, 0 ≤ weight L e
  valid : ∀ L ⊆ s, ∀ e ∈ inventory B s, weight L e ≠ 0 → Late e L
  covers : ∀ e ∈ inventory B s, probability (fun d => selected k B s d e) ≤
    ∑ L ∈ s.powerset, weight L e
  paid : ∀ L ⊆ s, (∑ e ∈ inventory B s, turnsFee s e * weight L e) ≤
    (bill B (s.card-L.card) L.card : ℚ)

def unitPrice (A : Row t) (B : ℕ) (u s L : Finset (Fin n)) : ℚ :=
  (share A.roots (t+22-B) (s.card-L.card) L.card u L : ℚ) / 2^(11*s.card)

theorem priceBound (A : Row t) (ht : t+11 ≤ B) (mono : Monotone (A.roots.up u.card))
    (c : Checks A.roots) (hi : u.card ≤ 28) (ne : u.card ≠ 1)
    (sub : L ⊆ s) (late : Late e L) :
    (1 / 2^e.1.length : ℚ) * (∏ i ∈ s, fee (t+11) (B+(e.2 i).lag) (e.2 i).bits) *
      (∏ i ∈ u, lagPrice A.roots u.card (t+11+11-B) (e.2 i).lag) ≤
      unitPrice A B u s L * turnsFee s e := by
  have h := groupPlain ht sub late
  rw [card_sdiff_of_subset sub] at h
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h (by positivity))
    (lagProduct mono c hi ne late) (by unfold lagPrice; positivity)
    (by unfold bits; positivity)).trans_eq ?_
  unfold unitPrice share turnsFee
  push_cast
  ring

theorem oneShapeBound (A : Row t) (ht : t+11 ≤ B) (mono : Monotone (A.roots.up u.card))
    (c : Checks A.roots) (hi : u.card ≤ 28) (ne : u.card ≠ 1)
    (w : Allocation k B s) (m : e ∈ inventory B s) :
    roleWeight A.roots k B (t+11) u s e ≤
      ∑ L ∈ s.powerset, unitPrice A B u s L * (turnsFee s e * w.weight L e) := by
  unfold roleWeight
  refine (mul_le_mul_of_nonneg_left (w.covers e m) (by unfold fee base lagPrice; positivity)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro L a
  have sub := mem_powerset.mp a
  by_cases z : w.weight L e = 0
  · simp [z]
  rw [←mul_assoc (unitPrice _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_right (priceBound A ht mono c hi ne sub (w.valid L sub e m z))
    (w.nn L sub e m)

#print axioms oneShapeBound

theorem fixedOfAllocation (A : Row t) (k : Fin 3) (hi : n ≤ 28)
    (branch : B = 28 ∨ B = 32) (route : Route.allowed t (.cut B))
    (mono : ∀ r, Monotone (A.roots.up r)) (c : Checks A.roots)
    (alloc : ∀ s : Finset (Fin n), s.Nonempty → Allocation k B s) :
    FixedSets A k n B := by
  apply fixedOfRaw A branch hi c
  intro u ne s hs
  have sub := containsMarks hs
  have little : u.card ≤ 28 := (show u.card ≤ n by simpa using card_le_univ u).trans hi
  let w := alloc s (mem_filter.mp hs).2.1
  apply NNRat.cast_le (K:=ℚ) |>.mp
  refine le_trans ?_ (NNRat.cast_le.mpr (massBound A B sub))
  change (∑ e ∈ inventory B s, roleWeight A.roots k B (t+11) u s e) ≤ _
  refine (sum_le_sum (fun e m => oneShapeBound A route.2.1 (mono u.card) c little ne w m)).trans ?_
  rw [sum_comm,NNRat.cast_sum]
  apply sum_le_sum
  intro L hL
  rw [←mul_sum]
  refine (mul_le_mul_of_nonneg_left (w.paid L (mem_powerset.mp hL))
    (by unfold unitPrice; positivity)).trans_eq ?_
  unfold unitPrice
  push_cast
  ring

#print axioms fixedOfAllocation
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
