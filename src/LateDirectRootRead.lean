import LateDirectRootRun
import LateDirectWireRead
import LateDirectOpening

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags.Wire
open Paths Finset Numeric Numeric.Lookup _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

theorem flat_start (u n k E T : ℕ) :
    Packed.value (rates u 0 n 3 (origin k)) E T = 1 := by
  change Packed.value (List.replicate (n-k) (Packed.old u 0)) E T = 1
  simp [Packed.value, Packed.old, num, List.prod_replicate]

theorem constant_start (u n k : ℕ) (H : ℕ → ℕ → ℕ) :
    Numeric.triangle u 0 n k (rates u 0 n 3 (origin k)) (n+1) H =
      den u 0 ^ n * ((16*radix 0)^(n-k) * H 0 0) := by
  simp only [Numeric.triangle,Numeric.total_eq,Numeric.times_eq,Packed.packed,Packed.base,flat_start,min_self]
  rw [sum_eq_single 0]
  · simp [slot,Packed.bump]
  · intro d hdmem hd
    refine mul_eq_zero.mpr (Or.inr ?_)
    apply sum_eq_zero
    intro e he
    have hp : slot n d e ≠ 0 := by
      intro h
      have z := (slotEq n d e (Nat.le_of_lt_succ (mem_range.mp hdmem))
        (Nat.le_of_lt_succ (mem_range.mp he)))
      have z1 := z.1
      have z2 := z.2.1
      rw [h,Nat.zero_mod] at z1
      rw [h,Nat.zero_div] at z2
      omega
    have h : 1 < (1+1:ℕ)^slot n d e := one_lt_pow₀ (by decide) hp
    rw [Nat.div_eq_of_lt h]
    simp
  · simp

theorem opening_read (P : Bank.Run.Prices) (u n : ℕ) (X : Bank.Run.Values)
    (k : ℕ) (hk : k ≤ 28) :
    Bank.Run.opening P u n X k =
      fineRaw (Twin.prices P) u 0 n (Twin.page X) false 3 (origin k) := by
  have h : Numeric.Lookup.eligible 0 k 0 0 false = true := by simp [Numeric.Lookup.eligible,hk]
  simp only [fineRaw,Reuse.arg_eq,Numeric.Lookup.pool,if_true,cut,Numeric.tail,Nat.lt_succ_self,add_zero,
    Numeric.Lookup.detail,show (origin k).k = k from rfl,constant_start,Bank.Run.opening,
    product_eq_run,Twin.next_read,Numeric.Lookup.column,Numeric.Lookup.choose,h,if_true]
  rfl

theorem start_read (T : Bank.Run.Tape) (P : Bank.Run.Prices) (u n N : ℕ)
    (hn : n ≤ 28) (h : Bank.Run.start T P u n N = true) :
    (tape T n).test (Twin.prices P) u n N = true := by
  simp only [Bank.Run.start,total_eq_run,total_eq,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [Tape.test,← full_eq,total_eq,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · suffices ∀ m ≤ n+1, Bank.every (fun k => decide (fineRaw (Twin.prices P) u 0 n
        (Twin.page (T.full n 1)) false 3 (origin k) < (tape T n).marker)) m = true from
      this _ le_rfl
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Bank.every,ih (by omega),Bool.true_and,← opening_read P u n _ m (by omega)]
      exact Bank.every_ok h.1 m (by omega)
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h.2
  intro k hk
  rw [opening_read P u n _ k (by have := mem_range.mp hk; omega)]
  simp only [Tape.initial,← full_eq]
  rfl

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags.Wire
