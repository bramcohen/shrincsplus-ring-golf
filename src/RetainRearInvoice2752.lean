import Uniform2754OrdinaryHistoryEvery
import WarmCaps2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.RearInvoice2752
open Contacts Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem limit_eq (z n w : ℕ) : WarmCaps2752.limit z n w = min w (Wave.bound z n) := by
  unfold WarmCaps2752.limit Wave.bound
  rw [Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

theorem window_eq (q z n w : ℕ) : Wave.window q z n w = WarmCaps2752.window z q n w := by
  induction n generalizing w with
  | zero => rw [Wave.window, WarmCaps2752.window, limit_eq]
  | succ n ih =>
    rw [Wave.window, WarmCaps2752.window, limit_eq, ih]
    by_cases h : w ≤ 1024
    · rw [if_pos h, if_pos h, min_assoc]
    · rw [if_neg h, if_neg h, min_comm _ w, ← min_assoc, min_self]

theorem invoice_eq (q z : ℕ) (d : Fin 4) (n : ℕ) :
    Wide.invoice q z 32 d n = WarmCaps2752.invoice z q (8+d.val+25) n := by
  fin_cases d <;>
    norm_num [Wide.invoice, demand, depth, Wave.longGoal, Wave.threshold, Wave.residual,
      window_eq, WarmCaps2752.invoice, WarmCaps2752.loss, Nat.shiftLeft_eq]

theorem root_eq (q z : ℕ) (d : Fin 4) (n : ℕ) (hn : n ≤ q) :
    floorDue q z d n = WarmCaps2752.invoice z q (8+d.val+25) n := by
  unfold floorDue
  simp only [invoice_eq]
  apply le_antisymm
  · exact inf'_le _ (mem_univ (⟨n,Nat.lt_succ_self n⟩ : Fin (n+1)))
  · apply le_inf'
    intro i _
    exact WarmCaps2752.invoice_anti _ _ (Nat.le_of_lt_succ i.isLt) hn

end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.RearInvoice2752
