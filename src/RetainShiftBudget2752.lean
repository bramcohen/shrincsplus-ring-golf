import RetainRearProgram2752
import WarmFeedBudget2752

namespace RetainShiftPack2752
open WarmDemand2752 (Level)
open WarmTotal2752 (cost)
open WarmSlot2752 (sound)
open WarmBound2752 (Budgets)
set_option autoImplicit false
set_option maxHeartbeats 1200000

def B : Nat := 2^21

def fees (q i : Nat) := RetainRearFields2752.levels q 4 i (RetainRearFields2752.depth i)

def masses (i : Nat) := (fees 0 i).map cost

theorem masses_eq (q i : Nat) : (fees q i).map cost = masses i := by
  unfold masses fees RetainRearFields2752.levels
  rw [List.map_map, List.map_map]
  simp only [Function.comp_def, cost, RetainRearFields2752.entry]

def checkMass (i a b : Nat) :=
  let ms := masses i
  let f := ms.reverse.foldl (WarmMenuFields2752.advance B) (1024,true)
  let t := ms.reverse.foldl (WarmMenuFields2752.advance B) (a,true)
  decide (ms.sum ≤ B ∧ f.2 = true ∧ f.1 < 16384 ∧ t.2 = true ∧ t.1 = b ∧
    a ≤ b ∧ b < 16384)

theorem last : checkMass 3 1024 1848 = true := by decide +kernel
theorem third : checkMass 2 1848 2804 = true := by decide +kernel
theorem second : checkMass 1 2804 5735 = true := by decide +kernel
theorem first : checkMass 0 5735 16211 = true := by decide +kernel

structure Budget (fs : List Level) (a b : Nat) : Prop where
  sum : (fs.map cost).sum ≤ B
  single : ∃ k < 16384, Budgets B fs k
  full : WarmFeedBudget2752.run B fs a = (b,true)
  le : a ≤ b
  small : b < 16384

theorem budget {i a b : Nat} (ok : checkMass i a b = true) (q : Nat) :
    Budget (fees q i) a b := by
  simp only [checkMass,decide_eq_true_eq] at ok
  obtain ⟨s,f,k,t,u,h,l⟩ := ok
  have e : (fees q i).map cost = masses i := masses_eq _ _
  have m : ((fees q i).map cost).sum ≤ B := e.symm ▸ s
  refine ⟨m,⟨(WarmSlot2752.run B (fees q i)).1,?_,sound B _ m ?_⟩,?_,h,l⟩
  · rw [WarmSlot2752.run,e]; exact k
  · rw [WarmSlot2752.run,e]; exact f
  · rw [WarmFeedBudget2752.run,e]
    exact Prod.ext u t

theorem positive (q i : Nat) : ∀ f ∈ fees q i, 0 < f.v := by
  intro f hf
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
  have lt := List.mem_range.mp hj
  change 0 < RetainRearFields2752.credit (RetainRearFields2752.depth i) j
  have h : RetainRearFields2752.depth i ≤ 8 := by unfold RetainRearFields2752.depth; split <;> decide
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem length (q i : Nat) : (fees q i).length ≤ 8 := by
  simp only [fees, RetainRearFields2752.levels, List.length_map, List.length_range,
    RetainRearFields2752.depth]
  split <;> decide

end RetainShiftPack2752
