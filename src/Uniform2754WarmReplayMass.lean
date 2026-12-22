import Uniform2754WarmReplayRank
import Uniform2754WarmReplayRoute
import Uniform2754WarmReplayGrid

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract
open _root_.Uniform2754.WarmReplayDigit Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096

theorem listSum (n : ℕ) (g : ℕ → ℤ) :
    (∑ k ∈ range n, g k) = ((List.range n).map g).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [sum_range_succ,List.range_succ,ih]

theorem inputSmall (a b : ℕ) (ha : a < 4) (hb : b < 4) :
    inputMass (inputs WarmGrid.midpoint (a,b)) ≤ 2^1000 := by
  have tab : (List.range 4).all (fun i => (List.range 4).all fun j =>
      decide (inputMass (inputs WarmGrid.midpoint (i,j)) ≤ 2^1000)) = true := by
    simp only [inputMass,listSum]
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at tab
  exact tab a ha b hb

theorem shiftSmall (d : ℕ) (hd : d < 180) :
    shiftMass (shifts 179 d) ≤ 2^330 := by
  have tab : (List.range 180).all (fun i =>
      decide (shiftMass (shifts 179 i) ≤ 2^330)) = true := by
    simp only [shiftMass,listSum]
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at tab
  exact tab d hd

def valid (L : Group) := L.all fun z =>
  decide (z.1.1.1 < 4 ∧ z.1.1.2 < 4 ∧ z.1.2 < 180)

def size (L : Group) := (L.map fun z => |z.2|).sum

theorem weightSmall {A iBits sBits : ℕ} {T : Moments}
    (entry : ∀ a b : ℕ, a < 4 → b < 4 → inputMass (inputs T (a,b)) ≤ 2^iBits)
    (shift : ∀ d : ℕ, d < 180 → shiftMass (shifts A d) ≤ 2^sBits)
    (L : Group) (ok : valid L = true) :
    weight A T L ≤ size L * (2^iBits * 2^sBits) := by
  induction L with
  | nil => simp [weight,size]
  | cons z L ih =>
    simp only [valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    have e := ih ok.2
    unfold weight size at e ⊢
    simp only [List.map_cons,List.sum_cons,add_mul]
    apply add_le_add _ e
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact mul_le_mul (entry _ _ ok.1.1 ok.1.2.1) (shift _ ok.1.2.2)
      (sum_nonneg fun _ _ => abs_nonneg _) (pow_nonneg (by decide) _)

def validRoutes (L : Routes) := L.all fun z => decide (z.1.length = 4) && valid z.2

def cost (L : Routes) := (L.map fun z => size z.2).sum

theorem massSmall {A iBits sBits : ℕ} {T : Moments}
    (entry : ∀ a b : ℕ, a < 4 → b < 4 → inputMass (inputs T (a,b)) ≤ 2^iBits)
    (shift : ∀ d : ℕ, d < 180 → shiftMass (shifts A d) ≤ 2^sBits)
    (L : Routes) (ok : validRoutes L = true) (c : ℕ) :
    mass A T L c ≤ cost L * (2^646 * (2^iBits * 2^sBits)) := by
  induction L with
  | nil => simp [mass,cost]
  | cons z L ih =>
    simp only [validRoutes,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    have e := ih ok.2
    unfold mass cost at e ⊢
    simp only [List.map_cons,List.sum_cons,add_mul]
    apply add_le_add _ e
    rw [mul_left_comm (size z.2)]
    apply mul_le_mul (rankSmall z.1 c ok.1.1) (weightSmall entry shift z.2 ok.1.2) _ (by decide +kernel)
    unfold weight
    apply List.sum_nonneg
    intro x hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (abs_nonneg _) (mul_nonneg
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      (sum_nonneg fun _ _ => abs_nonneg _))

theorem noCarry (L : Routes) (ok : validRoutes L = true) (small : cost L ≤ 2^20) (c : ℕ) :
    mass 179 WarmGrid.midpoint L c + 2^2047 < 2^2048 := by
  have h := (massSmall inputSmall shiftSmall L ok c).trans (mul_le_mul_of_nonneg_right small (by decide +kernel))
  exact lt_of_le_of_lt (add_le_add_left h _) (by decide +kernel)

#print axioms noCarry
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract
