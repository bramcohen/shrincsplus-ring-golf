import HeavyFortyTable2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Packed

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Alias29.FastEnd

def budget40 (L : Book) (n : ℕ) :=
  ∑ i ∈ range (n+2), ∑ r ∈ range (n+2), num40 L n i r

theorem num40_bound (L : Book) (n i r : ℕ) : num40 L n i r ≤ budget40 L n := by
  by_cases h : i+r ≤ n+1
  · have a := single_le_sum (f := fun j => num40 L n i j)
      (fun _ _ => Nat.zero_le _) (show r ∈ range (n+2) from mem_range.mpr (by omega))
    exact a.trans (single_le_sum (f := fun k => ∑ j ∈ range (n+2), num40 L n k j)
      (fun _ _ => Nat.zero_le _) (show i ∈ range (n+2) from mem_range.mpr (by omega)))
  · simp [num40,h]

def base40 (L : Book) (n : ℕ) := budget40 L n * 4096^n + 1
def center40 (j : ℕ) : Mix :=
  let t := 2048 / 2^(40-(j+1))
  ⟨2048-t,0,t⟩
def recent40 : Mix := ⟨2048,16,4⟩
def old40 : Mix := ⟨2048,1,1⟩

theorem center40_spec (j : ℕ) (lo : 36 ≤ j) (hi : j < 40) :
    (center40 j).small ∧ (center40 j).lane =
      ⟨1-1/(2:ℚ)^(40-(j+1)),1/(2:ℚ)^(40-(j+1)),0⟩ := by
  interval_cases j <;> constructor
  all_goals first | (unfold Mix.small center40; decide +kernel) |
    (simp only [center40,Mix.lane]; congr 1 <;> norm_num)

def read40 (L : Book) (j n a c i : ℕ) :=
  let B := base40 L n
  let y := powers B (n+2) (center40 j) recent40 old40 n a c * table B (n+2) (num40 L n)
  (digit B y (index (n+2) i 0) : ℚ) / ((den40 (n+1) : ℚ)*2048^n)

theorem read40_eq (L : Book) (ok : L.valid) {j n a c : ℕ} (lo : 36 ≤ j) (hi : j < 40)
    (ca : c ≤ a) (an : a ≤ n) (i : ℕ) (ii : i ≤ 1) :
    applyLanes id Coins.Forty.due (group40 j n a c) i 0 = read40 L j n a c i := by
  have fit : budget40 L n * 4096^n < base40 L n := Nat.lt_succ_self _
  have pos : budget40 L n < base40 L n := lt_of_le_of_lt
    (Nat.le_mul_of_pos_right _ (by positivity)) fit
  have hr : recent40.lane = ⟨1,4/2048,16/2048⟩ := by
    unfold recent40 Mix.lane
    congr 1 <;> norm_num
  have ho : old40.lane = ⟨1,1/2048,1/2048⟩ := by
    unfold old40 Mix.lane
    congr 1 <;> norm_num
  obtain ⟨hc,ec⟩ := center40_spec j lo hi
  have h := group_digit (center40 j) recent40 old40 hc
    (by unfold Mix.small recent40; decide) (by unfold Mix.small old40; decide)
    ca an fit (den40_pos (n+1)) (table_bound (n+2) pos (num40_bound L n))
    (table_rep pos (num40_bound L n) (num40_eq L ok n)) i ii
  rw [hr,ho,ec] at h
  exact h

#print axioms num40_bound
#print axioms center40_spec
#print axioms read40_eq
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
