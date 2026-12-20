import Uniform2754IncompleteTerminalFactor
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
namespace Terminal
open _root_.Uniform2754.IncompleteEndFold (pone)

def namedSlot (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (bs : List Bool) (j : ℕ)
    (s u : Finset (Fin n)) : ℚ :=
  if 1 ≤ s.card ∧ s.card ≤ 28 then
    ∑ z ∈ layouts B bs j s.card s u, Layout.bill p z
  else 0

theorem slotEq (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (bs : List Bool) (j : ℕ)
    (s u : Finset (Fin n)) :
    namedSlot p B bs j s u = factor s.card (s ∩ u).card * slotSum p B bs j s.card (s ∩ u).card := by
  rw [namedSlot,slotSum]
  split
  · exact layoutSum p B bs j s u rfl
  simp

def namedRows (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (bs : List Bool) (w : ℕ)
    (u : Finset (Fin n)) : List ℕ → Finset (Fin n) → ℚ
  | [], s => if s = ∅ then 1 else 0
  | i::L, s => ∑ m ∈ range (s.card+1), ∑ d ∈ range ((s ∩ u).card+1),
      ∑ v ∈ splits s u m d, namedSlot p B bs (w+i) v u * namedRows p B bs w u L (s \ v)

theorem rowsNN (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (bs : List Bool) (w : ℕ)
    (L : List ℕ) (h r : ℕ) : 0 ≤ repairRows p B bs w L h r := by
  induction L generalizing h r with
  | nil => rw [repairRows]; positivity
  | cons i L ih =>
    rw [repairRows]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (slotNN ..) (ih ..)

theorem namedRowsLe (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (bs : List Bool) (w : ℕ)
    (u : Finset (Fin n)) (L : List ℕ) (s : Finset (Fin n)) :
    namedRows p B bs w u L s ≤ factor s.card (s ∩ u).card *
      repairRows p B bs w L s.card (s ∩ u).card := by
  induction L generalizing s with
  | nil =>
    rw [namedRows,repairRows]
    by_cases z : s = ∅
    · simp [z,factor,pone]
    rw [if_neg z]
    exact mul_nonneg (factorNN ..) (by positivity)
  | cons i L ih =>
    rw [namedRows,repairRows,mul_sum]
    apply sum_le_sum
    intro m _
    rw [mul_sum]
    apply sum_le_sum
    intro d _
    apply sumSplits _ _ _ _ _ _ (mul_nonneg (slotNN ..) (rowsNN ..))
    intro v hv
    obtain ⟨_,sz,marked,_,other,rest⟩ := splitSizes hv
    rw [slotEq]
    refine le_trans (mul_le_mul_of_nonneg_left (ih (s \ v)) (mul_nonneg (factorNN ..) (slotNN ..))) ?_
    rw [sz,marked,other,rest]
    exact le_of_eq (by ring)

#print axioms namedRowsLe
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
