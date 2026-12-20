import Uniform2754CarrierFourthValue
import Uniform2754CarrierFourthGather

/-! A path contributes to a unique mark count and one prefix of the
future reuse row. Each survivor count uses the same prior group. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
open _root_.Uniform2754.CarrierDerivative.FourthMenu
noncomputable section
set_option maxHeartbeats 2200000

def path (T : Table) (r : FourthMenu) (k u a b lo hi y : ℕ) (ws : List ℕ) :=
  if (indices ws).2.1 = r.menu.input.e then
    ∑ i ∈ range (r.a+1), (through T (block r k i ws) lo hi u a b).coeff y
  else 0

theorem path_le (T : Table) (r : FourthMenu) (k u a b lo hi y V : ℕ) (ws : List ℕ)
    (hk : k ≤ r.a) (size : r.a+r.menu.input.e+r.demand=k+u)
    (grp : a ≤ r.demand ∧ r.demand ≤ b) (lim : r.demand ≤ V)
    (ok : ∀ i ≤ r.a, (block r k i ws).valid) (pay : Paid T r (k+u) lo hi) :
    path T r k u a b lo hi y ws * 2^144 ≤
      totalCharge V y (pathCost r (k+u) ws) := by
  by_cases hit : (indices ws).2.1 = r.menu.input.e
  · let v := (indices ws).1-r.menu.input.e
    have early : (indices ws).2.1 ≤ (indices ws).1 := (ok 0 (Nat.zero_le _)).2.1
    have ret : (indices ws).2.2 ≤ (indices ws).1 := (ok 0 (Nat.zero_le _)).2.2.1
    have marks : (indices ws).1 = v+r.menu.input.e := by unfold v; omega
    have step (i : ℕ) (hi' : i ∈ range (r.a+1)) :
        (through T (block r k i ws) lo hi u a b).coeff y =
          if v ≤ r.demand then ∑ x ∈ range (r.demand-v+1),
            value T (block r k i ws) lo hi (r.demand-v) x * factor v x y
          else 0 := by
      have eq : (block r k i ws).fresh+(block r k i ws).early+r.demand=u := by
        simp only [block,hit]
        omega
      have h := through_coeff T _ (ok i (Nat.le_of_lt_succ (mem_range.mp hi')))
        lo hi u a b r.demand y eq grp
      simpa only [block,hit,v] using h
    rw [path,if_pos hit,sum_congr rfl step,totalCharge]
    by_cases good : v ≤ r.demand
    · simp only [good,if_true]
      rw [sum_eq_single_of_mem v (mem_range.mpr (by omega : v < V+1))]
      · have sub : range (r.demand-v+1) ⊆ range (V-v+1) := range_mono (by omega)
        rw [← sum_subset sub]
        · rw [sum_comm,sum_mul]
          refine sum_le_sum fun x hx => ?_
          have fit : v+x ≤ r.demand := by simp only [mem_range] at hx; omega
          rw [← sum_mul,mul_right_comm,pathCost,if_pos fit,Ranked.selectPath,if_pos ⟨marks,hit⟩]
          exact mul_le_mul_of_nonneg_right
            (value_le T r _ k lo hi v x ws hk size marks ret fit pay) (factor_nn _ _ _)
        · intro x _ hx
          simp only [mem_range] at hx
          rw [pathCost,if_neg (by omega),zero_mul]
      · intro j _ ne
        refine sum_eq_zero fun x _ => ?_
        simp [pathCost,Ranked.selectPath,show (indices ws).1 ≠ j+r.menu.input.e by omega]
    · simp only [good,if_false,sum_const_zero,zero_mul]
      refine le_of_eq (sum_eq_zero fun j _ => sum_eq_zero fun x _ => ?_).symm
      unfold pathCost Ranked.selectPath
      split <;> [split; skip] <;> first | omega | rw [zero_mul]
  · simp [path,hit,totalCharge,pathCost,Ranked.selectPath]

#print axioms path_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
