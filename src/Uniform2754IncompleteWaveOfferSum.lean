import Uniform2754IncompleteWaveOfferPrice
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
open _root_.Uniform2754.IncompleteRows (Row chord suffixChord lowerNode upperNode)
variable {B : ℕ}

def liveOwners (n : ℕ) := univ.filter (fun s : Finset (Fin n) => s.Nonempty)

def total (A : Row t) (B : ℕ) (D : Fin n → Option Spot) :=
  ∑ s ∈ liveOwners n, ∑ L ∈ s.powerset,
    multiplier A B D s L * (bill B (s.card-L.card) L.card : ℚ)

def setPrice (A : Row t) (B : ℕ) (u s : Finset (Fin n)) : ℚ :=
  ∑ L ∈ s.powerset, unitPrice A B u s L * (bill B (s.card-L.card) L.card : ℚ)

theorem reorder (A : Row t) (B : ℕ) (D : Fin n → Option Spot) :
    total A B D = ∑ u : Finset (Fin n), labelFactor A.roots B (t+11) D u *
      ∑ s ∈ eligible u, setPrice A B u s := by
  unfold total liveOwners eligible
  simp_rw [sum_filter,mul_sum]
  rw [sum_comm (s:=univ) (t:=univ)]
  apply sum_congr rfl
  intro s _
  by_cases ne : s.Nonempty
  · simp only [if_true,ne,true_and,mul_ite,mul_zero,←sum_filter]
    rw [show (univ.filter fun u => u ∈ marksFor s) = marksFor s by ext; simp]
    unfold multiplier setPrice
    simp_rw [sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  simp [ne]

theorem setBound (A : Row t) (B : ℕ) (u s : Finset (Fin n)) (sub : u ⊆ s) :
    setPrice A B u s ≤ (cost A B u.card s.card 0 : ℚ) := by
  refine le_trans ?_ (NNRat.cast_le.mpr (massBound A B sub))
  rw [NNRat.cast_sum,setPrice]
  apply sum_le_sum
  intro L _
  unfold unitPrice
  push_cast
  exact le_of_eq (by ring)

theorem allSets (A : Row t) (branch : B = 28 ∨ B = 32) (hi : n ≤ 28)
    (c : Checks A.roots) (u : Finset (Fin n)) :
    (∑ s ∈ eligible u, setPrice A B u s) ≤ (suffixPrice A n B u.card : ℚ) := by
  by_cases ne : u.card = 1
  · have empty : eligible u = ∅ := by
      apply eq_empty_of_forall_notMem
      intro s hs
      rcases mem_insert.mp (mem_filter.mp hs).2.2 with rfl | m
      · simp at ne
      have := (mem_filter.mp m).2
      omega
    rw [empty,sum_empty]
    positivity
  have small : u.card ≤ n := by simpa using card_le_univ u
  rw [decompose A B hi small]
  refine (sum_le_sum fun s hs => setBound A B u s (containsMarks hs)).trans ?_
  rw [←NNRat.cast_sum]
  apply NNRat.cast_le.mpr
  have rel (s : Finset (Fin n)) := costCurve A B s.card ne (small.trans hi) c
  by_cases z : u.card = 0
  · rw [chord,if_pos z]
    refine le_trans (sum_le_sum ?_) (endSum A B hi u 4)
    intro s _
    simpa only [Terminal.Curve,if_pos z,atNode A _ _ _ branch (by decide : (4:ℕ) ≠ 0)] using rel s
  refine suffixChord (eligible u) A.roots (by omega : 2 ≤ u.card)
    _ (fun e s => endpoint A B u.card e s.card) _ (endSum A B hi u) ?_
  intro s _
  have l : lowerNode u.card ≠ 0 := by unfold lowerNode; split_ifs <;> decide
  have b : upperNode u.card ≠ 0 := by unfold upperNode; split_ifs <;> decide
  simpa only [Terminal.Curve,if_neg z,atNode A _ _ _ branch l,atNode A _ _ _ branch b] using rel s

#print axioms allSets
#print axioms reorder
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
