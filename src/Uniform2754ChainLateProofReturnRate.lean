import Uniform2754ChainLateProofReturnGap

/-! Return probabilities after accounting for the paid release fee. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover

def releaseFee (a : ℕ) := if a ≤ 1 then 1 else if a = 2 then 2 else 4

def returnDen (D : ℕ) := if D = 2049 then 2048 else if D = 1024 then 1024 else 512

def rangeCase (D : ℕ) := D = 2049 ∨ D = 1024 ∨ D = 1023

theorem ageTable : ∀ a : Fin 5, ∀ u : Fin 12, ∀ D ∈ [2049,1024,1023],
    D < (a.val+1)*2^u.val →
      (8 ≤ u.val ∧ (D = 2049 → 9 ≤ u.val)) ∧
      returnDen D ≤ releaseFee a.val * 2^u.val := by
  decide +kernel

theorem agePrice {D a u : ℕ} (dist : rangeCase D) (pos : 0 < a) (offset : a ≤ 4)
    (reach : D < (a+1)*2^u) :
    (8 ≤ u ∧ (D = 2049 → 9 ≤ u)) ∧ returnDen D ≤ releaseFee a * 2^(min 11 u) := by
  have h : D < (a+1)*2^(min 11 u) := by
    by_cases le : u ≤ 11
    · rwa [min_eq_right le]
    rw [min_eq_left (by omega : 11 ≤ u)]
    unfold rangeCase at dist
    norm_num
    omega
  have l : D ∈ [2049,1024,1023] := by simpa [rangeCase] using dist
  obtain ⟨⟨x,y⟩,z⟩ := ageTable ⟨a,by omega⟩ ⟨min 11 u,by omega⟩ D l h
  exact ⟨⟨x.trans (min_le_right _ _),fun e => (y e).trans (min_le_right _ _)⟩,z⟩

theorem returnRate {k : Fin 3} {r t a D : ℕ} {H : Ticket → Prop} (x : Path)
    (s : Site) (rt : r ≤ t) (ht : t ≤ 46) (stable : Exposed k r H)
    (pos : 0 < a) (offset : a ≤ 4) (dist : rangeCase D)
    (init : ∀ y, H y → offsetAt x (Event.path k y) r a)
    (far : distant (x.site t) s D) :
    probability (fun y => H y ∧ (Event.path k y).site t = s) ≤
      probability H * ((releaseFee a : ℚ) / returnDen D) := by
  by_cases hit : ∃ y, H y ∧ (Event.path k y).site t = s
  · obtain ⟨y,h,rfl⟩ := hit
    have fee := (agePrice dist pos offset (ageRequired rt pos (init y h) far)).2
    refine (pointAfter stable rt ht _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (probNN _)
    have pd : 0 < returnDen D := by unfold returnDen; split_ifs <;> decide
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast fee
  · have h := not_exists.mp hit
    have nonneg : 0 ≤ probability H * ((releaseFee a : ℚ) / returnDen D) :=
      mul_nonneg (probNN _) (by positivity)
    simpa only [probability,Masks.ind,if_neg (h _),avgConst] using
      (show (0:ℚ) ≤ probability H * ((releaseFee a : ℚ) / returnDen D) from nonneg)

#print axioms returnRate
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
