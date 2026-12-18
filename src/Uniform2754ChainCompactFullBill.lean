import Uniform2754ChainCompactFull
import Uniform2754ChainCompactEndGrid
namespace Uniform2754.ChainCompact.Full
open Finset Uniform2754.Small
open Short2755.Primary.RootGame.Alias29.Reentry
open ChainBins.Group Paired.ChainHistory
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

def destination (p : Page.Store) (q b : ℕ) (s : Mix.State) (high : Bool) :=
  if b=10 then Page.terminal q s else Page.lane p q (b+1) s high

def endpoint (p : Page.Store) (q b : ℕ) (high : Bool) : CountTable :=
  fun v i => (destination p q b (End.asState v) high i : ℚ)/End.S

theorem pay_eq (o : Mix.Outcome) (m i : ℕ) (v : ℕ → ℕ) :
    pay o m i v = ∑ j ∈ range 13, fieldAt 160 o.raw j * v (ChainActive.lane i m j) := by
  rw [sum_range_succ' (n:=12),add_comm]
  by_cases h : i=0
  · rw [← Fin.sum_univ_eq_sum_range]
    simp only [pay,h,if_true,Cell.mass_eq,Cell.fixed,Cell.coeff,
      ChainActive.lane,one_mul,add_mul,sum_mul]
  · simp only [pay,h,if_false,Cell.fixed,Cell.coeff,End.sumN,End.maprange,
      ChainActive.lane,one_mul]

theorem bill_eq (blob : Blob) (p : Page.Store) (q u b : ℕ) (v : Kind → ℕ)
    (t l i r : ℕ) (high : Bool) :
    ChainActive.bill b (v .center) t l v (endpoint p q b high) i
      (End.matrix (v .center+(t+l)) (blob (Packed.shape u b) (v .center) r (t+l))) =
    (role blob p q u b (End.asState v) i t l r high : ℚ) /
      (End.S * ChainActive.denom b (v .center) (t+l) : ℕ) := by
  rw [ChainActive.bill,Nat.cast_mul,←div_div]
  congr 1
  simp only [role,pay_eq]
  rw [End.enumerate _ _ _ (by intros; simp [fieldAt]),End.triangle_swap]
  unfold ChainActive.contract
  simp only [Nat.cast_sum,Nat.cast_mul,sum_div]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro j _
  simp only [endpoint,destination,End.matrix,End.row,End.move,mul_div_assoc]
  rfl

#print axioms bill_eq
end Uniform2754.ChainCompact.Full
