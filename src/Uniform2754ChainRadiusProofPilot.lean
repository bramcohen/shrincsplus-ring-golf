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
section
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

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace Pilot
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

def tiny : Context := ⟨3,2,0,3,1,0,2,[⟨2,1/2048,0⟩]⟩


def atCard (far : Bool) (tags : List ℕ) := PackedRow.finalPrice tiny 0 far tags [] []

theorem cut (far : Bool) (tags : List ℕ)
    (big : (if far then 1 else 2) < tags.length) : atCard far tags = 0 := by
  have bound : tiny.common < (input 0 far tags []).length := by
    cases far <;> simp [tiny,input] at * <;> omega
  unfold atCard PackedRow.finalPrice listPrice
  dsimp only
  split
  · unfold ChainRim.evaluate
    exact sum_eq_zero fun s _ => sum_eq_zero fun r _ =>
      if_neg (fun h => Nat.not_le_of_lt bound h.1)
  rfl

theorem skipFirst : Sparse.empty (rule 3 0) 520 126 500 2 = true := by decide +kernel
theorem skipSecond : Sparse.empty (rule 3 0) 520 126 246 1 = true := by decide +kernel
theorem first : rule 3 0 254 500 = .split 2 := by
  have h : opcode 3 0 254 500 = 2 := by decide +kernel
  simp [rule,h]
theorem second : rule 3 0 254 246 = .split 1 := by
  have h : opcode 3 0 254 246 = 2 := by decide +kernel
  simp [rule,h]

theorem menus :
    PackedRow.run tiny 3 1 0 (fun _ => 0) 0 {0} ∅ (program 3 0) =
    scList (rule 3 0) 521 254 500 (atCard false) +
    scList (rule 3 0) 521 254 246 (atCard true) := by
  unfold PackedRow.run
  have a : Ordinary2754.Second.need 3 (Ordinary2754.cap 3) (28+(0:Fin 4).val+1) 512 = 500 := by decide +kernel
  have b : 256-Wave.window 3 (Ordinary2754.cap 3) (36-(28+(0:Fin 4).val+1)) 256-3*2 = 246 := by decide +kernel
  have c (far : Bool) : PackedRow.oneMask tiny 3 (Ordinary2754.cap 3) 1 (fun _ => 0) 0 {0} ∅ (program 3 0) far = atCard far := by
    funext tags
    simp [PackedRow.oneMask,earlySlots,Witness.suffix,stackList,PackedRow.fine,History2754.firstLoss,atCard]
  simp only [a,b,c,Nat.sub_zero]
  rfl


theorem shrink :
    PackedRow.run tiny 3 1 0 (fun _ => 0) 0 {0} ∅ (program 3 0) =
    atCard false [254,254] / 2 + atCard true [254] := by
  have a := Sparse.skip skipFirst (g:=fun d => atCard false (List.replicate 0 254 ++ d))
    (fun l h => cut _ _ (by simpa using h))
  have b := Sparse.skip skipSecond (g:=fun d => atCard false (List.replicate 1 254 ++ d))
    (fun l h => cut _ _ (by simp;omega))
  have c := Sparse.skip skipSecond (g:=fun d => atCard true (List.replicate 0 254 ++ d))
    (fun l h => cut _ _ (by simpa using h))
  rw [menus]
  conv_lhs =>
    lhs; rw [scList]
  conv_lhs =>
    rhs; rw [scList]
  have lower : History2754.lower 254 = 126 := by decide +kernel
  norm_num [first,second,sum_range_succ,lower,Nat.factorial,List.replicate_succ] at a b c ⊢
  rw [a,b,c]
  ring

def two (fees : List (Bool → ℚ)) :=
  rowEval 2 0 0 0 0 tiny.blocks (fun k => sleepers 1 (1-k)) 0
    (Assignment.coeff (fees.map (padded (earlyK 3 2 0))))
    (duplex [] 0)

theorem two_eq (far : Bool) (tags : List ℕ) (h : (input 0 far tags []).length = 2) :
    atCard far tags = two (input 0 far tags []) := by
  unfold atCard PackedRow.finalPrice listPrice
  dsimp only [List.reverse_nil]
  have ok : availableCards [] := by simp [availableCards]
  simp only [ok,and_self,if_true,h,ChainRim.evaluate,tiny,List.length_nil,finalRates]
  rw [sum_range_one,sum_range_succ,sum_range_succ,sum_range_one]
  simp [Assignment.feasible,two,tiny]

theorem pairValue :
    (two (input 0 false [254,254] []) / 2 + two (input 0 true [254] [])) * 2^180 ≤
      (993221953221416341907410248186450511 : ℚ) := by decide +kernel

theorem testTiny :
    PackedRow.run tiny 3 1 0 (fun _ => 0) 0 {0} ∅ (program 3 0) * 2^180 ≤
      (993221953221416341907410248186450511 : ℚ) := by
  rw [shrink,two_eq false _ (by rfl),two_eq true _ (by rfl)]
  exact pairValue

#print axioms testTiny
end Pilot
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
