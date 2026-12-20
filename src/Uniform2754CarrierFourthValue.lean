import Uniform2754CarrierFourthCharge

/-! Bound a path at fixed future reuse x by the decoded incoming
moments. Only loads reached by this path need a price. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
noncomputable section
set_option maxHeartbeats 1800000

def block (r : FourthMenu) (k i : ℕ) (ws : List ℕ) : Block :=
  ⟨k,r.a-k,i,(indices ws).1,(indices ws).2.1,(indices ws).2.2,
    r.weights i,(ws.map fee).prod⟩

def Paid (T : Table) (r : FourthMenu) (L lo hi : ℕ) :=
  ∀ i ≤ r.a, ∀ d ≤ r.demand, ∀ x ≤ d, ∀ t, i+d+t ≤ L →
    TwoPool.tableMoment T i (d+t) lo hi t x * 2^144 ≤ r.seed L d x i t

theorem value_le (T : Table) (r : FourthMenu) (L k lo hi v x : ℕ) (ws : List ℕ)
    (hk : k ≤ r.a) (size : r.a+r.menu.input.e+r.demand=L)
    (marks : (indices ws).1 = v+r.menu.input.e) (ret : (indices ws).2.2 ≤ (indices ws).1)
    (hx : v+x ≤ r.demand) (pay : Paid T r L lo hi) :
    (∑ i ∈ range (r.a+1), value T (block r k i ws) lo hi (r.demand-v) x) * 2^144 ≤
      ((ws.map fee).prod : ℚ) * r.lanes L v x (indices ws).2.2 := by
  simp only [value,localFee,release,block,Block.departures,Block.opened,Nat.add_sub_of_le hk,
    Nat.add_sub_cancel_left,Bool.false_eq_true,if_false,FourthMenu.lanes,sum_mul,mul_sum]
  refine sum_le_sum fun i hi' => sum_le_sum fun u hu => ?_
  simp only [mem_range] at hi' hu
  have le := pay i (by omega) (r.demand-v) (by omega) x (by omega)
    ((indices ws).2.2+u) (by omega)
  rw [mul_assoc _ (TwoPool.tableMoment _ _ _ _ _ _ _) _]
  refine (mul_le_mul_of_nonneg_left le (by positivity)).trans_eq ?_
  ring

#print axioms value_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
