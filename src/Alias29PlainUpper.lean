import Alias29MixRows
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 17000
def forwardPower (z : Count) (q t : ℕ) := 2*z.tx+min z.ty (min z.y (q-t-z.x))
def fallback (u q b : ℕ) (z : Count) (t i : ℕ) :=
  (2:ℚ)^forwardPower z q t * dyad (Integer.uniform u q (10-b) i)
theorem fallbackBound (u q b : ℕ) (z : Count) (t i j : ℕ) (hi : i≤t) (ht : t≤q) :
    price u q (b+1) (z.next q t i 0) j ≤ fallback u q b z t i := by
  refine (underEnvelope _ _ _ _ _ (by simp [Count.next]) (by simp [Count.next];omega)).trans_eq ?_
  simp [envelope,fallback,reservePower,forwardPower,Count.next,show 11-(b+1)=10-b by omega]
theorem pieceBound (u b s q r k a c : ℕ) (z : Count) (tag : ℕ → ℕ → Bool) (i : ℕ)
    (hs : Integer.legalSlot (Integer.shape b) s) (hb : Integer.blocked s a c=false)
    (hk : k≠0) (ht : k+a+c≤6) (hq : k+a+c ≤ q) (hi : i ≤ k+a+c)
    (hn : tag (k+a+c) i=false) :
    piece b s q r k a c z tag (price u q (b+1)) i ≤
    (Integer.scalar (Integer.shape b) s k a c i:ℚ) * fallback u q b z (k+a+c) i := by
  simp only [piece,hn,Bool.false_eq_true,if_false,div_one,Integer.scalar,hk,
    show ¬ k+a+c≥7 by omega,binsMass,Nat.cast_add,Nat.cast_sum,add_mul,sum_mul]
  have e := fallbackBound u q b z (k+a+c) i
  refine add_le_add (sum_le_sum ?_) (mul_le_mul_of_nonneg_left (e _ hi hq) (by positivity))
  intro j _
  have h := (binsOrder b s k a c i j hs hb hk ht hi).1
  refine (add_le_add (mul_le_mul_of_nonneg_left (e _ hi hq) (by positivity))
      (mul_le_mul_of_nonneg_left (e _ hi hq) (by positivity))).trans_eq ?_
  rw [←add_mul,gain,Nat.cast_sub h];ring
theorem divisorPos (b k a c : ℕ) : 0 < Integer.divisor (Integer.shape b) k a c := by
  have h : 0 < FastRows.radix (Integer.shape b) := (limits (Integer.shape b)).1
  unfold Integer.divisor; split_ifs <;> positivity
theorem rawBound (u b s q r k a c : ℕ) (z : Count) (tag : ℕ → ℕ → Bool)
    (hs : Integer.legalSlot (Integer.shape b) s) (hb : Integer.blocked s a c=false)
    (ht : k+a+c ≤ 28) (hq : k+a+c ≤ q) (hn : ∀ i, tag (k+a+c) i=false) :
    blockFee b s q r k a c z tag (price u q (b+1)) / (16*(radix b:ℚ))^(k+a+c) ≤
    (∑ i ∈ range (k+a+c+1), (Integer.scalar (Integer.shape b) s k a c i:ℚ) *
      fallback u q b z (k+a+c) i) / divCost b k a c := by
  have hd : 0 ≤ divCost b k a c := by unfold divCost; positivity
  by_cases h : k+a+c≥7 ∨ k=0
  · rw [flatBill _ _ _ _ _ _ _ _ _ _ (by unfold Integer.legalSlot at hs;omega) ht h]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i hi => ?_) hd
    exact mul_le_mul_of_nonneg_left (fallbackBound _ _ _ _ _ _ _ (by have := mem_range.mp hi;omega) hq)
      (by positivity : (0:ℚ) ≤ (Integer.scalar (Integer.shape b) s k a c i:ℚ))
  rw [mixBill _ _ _ _ _ _ _ _ _ _ hs hb (by omega) (by omega)]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i hi => pieceBound _ _ _ _ _ _ _ _ _ _ _
    hs hb (by omega) (by omega) hq (Nat.le_of_lt_succ (mem_range.mp hi)) (hn i)) hd
#print axioms rawBound
end
end Short2755.Primary.RootGame.Alias29.Reentry
