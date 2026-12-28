import LateDirectLevelRun
import LateDirectDouble

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.LateLanes.Double
open Finset _root_.Alias29.Radix _root_.Uniform2754.LateProduct.Fast.Bank.Run
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 2200000

def count (n : ℕ) := n*(n+1)+n

def source (n : ℕ) (keep : ℕ → Bool) (T : Levels) (a x : ℕ) :=
  let r := x%(n+1)
  let d := x/(n+1)
  if keep d then if a+r+d ≤ n then T d a r else 0 else 0

theorem blocks (F : ℕ → ℕ) (b m : ℕ) :
    (∑ x ∈ range (m*b), F x) = ∑ d ∈ range m, ∑ r ∈ range b, F (d*b+r) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ _ m]

theorem run_total (f : ℕ → ℕ) (m : ℕ) :
    _root_.Uniform2754.LateProduct.Fast.Bank.Run.total f m = ∑ j ∈ range m, f j := by
  induction m with
  | zero => simp [_root_.Uniform2754.LateProduct.Fast.Bank.Run.total]
  | succ m ih => rw [_root_.Uniform2754.LateProduct.Fast.Bank.Run.succ,ih,sum_range_succ]

theorem source_eq (n : ℕ) (keep : ℕ → Bool) (T : Levels) (a d r : ℕ) (hr : r ≤ n) :
    source n keep T a (d*(n+1)+r) =
      if keep d then if a+r+d ≤ n then T d a r else 0 else 0 := by
  have l : r < n+1 := Nat.lt_succ_of_le hr
  unfold source
  rw [Nat.add_comm (d*(n+1)),Nat.mul_comm d,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,
    Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt l,zero_add]

theorem source_stop (n : ℕ) (keep : ℕ → Bool) (T : Levels) (a x : ℕ)
    (h : count n < x) : source n keep T a x = 0 := by
  have hd : n+1 ≤ x/(n+1) := by
    rw [Nat.le_div_iff_mul_le (by omega),Nat.succ_mul]
    unfold count at h
    omega
  simp [source,show ¬a+x%(n+1)+x/(n+1) ≤ n by omega]

theorem seed_eq (n : ℕ) (keep : ℕ → Bool) (T : Levels) (a : ℕ) :
    Span.seed n keep T a = _root_.Alias29.Radix.encode (2^Span.bits n) (count n+1) (source n keep T a) := by
  have sz : count n+1 = (n+1)*(n+1) := by unfold count; ring
  rw [Span.seed,run_total,_root_.Alias29.Radix.encode,sz,blocks]
  refine sum_congr rfl fun d _ => ?_
  simp only [run_total,Nat.shiftLeft_eq,pow_mul 2 (Span.bits n),Finset.sum_mul]
  split
  · rename_i hd
    refine sum_congr rfl fun r hr => ?_
    rw [source_eq n keep T a d r (Nat.le_of_lt_succ (mem_range.mp hr)),if_pos hd]
    split
    · rw [pow_add]
      ac_rfl
    simp
  rename_i hd
  symm
  refine sum_eq_zero fun r hr => ?_
  rw [source_eq n keep T a d r (Nat.le_of_lt_succ (mem_range.mp hr)),if_neg hd,zero_mul]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.LateLanes.Double
