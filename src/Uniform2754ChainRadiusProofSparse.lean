import Uniform2754ChainRadiusProofReduced
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace Sparse

def empty (f : ℕ → ℕ → Move) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => false
  | n+1,h,k,b =>
    if k=0 then false else
    match f h k with
    | .stop => false
    | .draw => if b=0 then true else
        (List.range (h+1)).all fun v => if v ∈ levels ∧ 0 < v then empty f n h (k-v) (b-1) else true
    | .split c =>
      if k ≤ c*h then
        (List.range (min b c+1)).all fun m => decide (m*h < k) && empty f n (lower h) (k-m*h) (b-m)
      else false

theorem scZero (f : ℕ → ℕ → Move) (n h k : ℕ) : scList f n h k (fun _ => 0) = 0 := by
  induction n generalizing h k with
  | zero => simp [scList]
  | succ t it =>
    rw [scList]
    split
    · rfl
    cases f h k <;> simp [it]

theorem skip {f : ℕ → ℕ → Move} {n h k b : ℕ} {g : List ℕ → ℚ}
    (test : empty f n h k b = true) (limit : ∀ a, b < a.length → g a = 0) :
    scList f n h k g = 0 := by
  induction n generalizing h k b g with
  | zero => simp [empty] at test
  | succ n ih =>
    rw [empty] at test
    rw [scList]
    split
    · rename_i e; simp [e] at test
    rename_i ne
    rw [if_neg ne] at test
    cases e : f h k <;> simp only [e] at test
    · contradiction
    · apply sum_eq_zero
      intro v hv
      by_cases bz : b=0
      · have zero : (fun d => g (v::d)) = fun _ => 0 := by
          funext d; apply limit; simp [bz]
        rw [zero]
        rw [scZero,mul_zero]
      rw [if_neg bz] at test
      obtain ⟨pos,le⟩ := (mem_filter.mp hv).2
      have ok := List.all_eq_true.mp test v (List.mem_range.mpr (by omega))
      rw [if_pos ⟨(mem_filter.mp hv).1,pos⟩] at ok
      rw [ih ok (fun a ha => limit (v::a) (by simp;omega)),mul_zero]
    · rename_i c
      by_cases hk : k ≤ c*h
      · simp only [if_pos hk] at test ⊢
        apply sum_eq_zero
        intro m hm
        by_cases bm : b < m
        · have zero : (fun d => g (List.replicate m h ++ d)) = fun _ => 0 := by
            funext d; apply limit; simp;omega
          split
          · rw [limit _ (by simp;omega),zero_div]
          rw [zero]
          rw [scZero,zero_div]
        have ok := List.all_eq_true.mp test m (List.mem_range.mpr (by have := mem_range.mp hm;omega))
        simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
        rw [if_neg (not_le.mpr ok.1),ih ok.2 (fun a ha =>
            limit (List.replicate m h ++ a) (by simp;omega)),zero_div]
      simp [hk] at test

#print axioms skip
end Sparse
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
