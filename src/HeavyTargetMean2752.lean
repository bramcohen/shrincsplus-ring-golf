import HeavyTargetSplit2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace Target
open GuardPower.Exchange

theorem win_mean (p : Bits 7 → Bool) (i : ℕ)
    (h : (univ.filter fun x => p x).card * 2^i = 128) (m : ℚ) :
    avg (fun x => if p x then m else 0) = m / 2^i := by
  have eq : ((univ.filter fun x => p x).card : ℚ) * 2^i = 128 := by exact_mod_cast h
  have size : Fintype.card (Bits 7) = 128 := by
    rw [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    decide
  rw [avg,← sum_filter,sum_const,nsmul_eq_mul,size,Nat.cast_ofNat,
      div_eq_div_iff (by norm_num) (by positivity)]
  rw [mul_right_comm,eq,mul_comm]

theorem zero_mean (d : Fin 6) (m : ℚ) :
    avg (fun x => if zeros x (d.val+1) then m/2 else 0) = m / 2^(d.val+2) := by
  rw [win_mean _ (d.val+1) (zero_count d),pow_succ (2 : ℚ) (d.val+1)]
  ring

theorem first_mean (i : ℕ) (hi : i < 6) (m : ℚ) :
    avg (fun x => if firstOne x i then m else 0) = m / 2^(i+1) :=
  win_mean _ _ (first_count ⟨i,hi⟩) _

theorem mean_sum {T : Type} (s : Finset T) (f : T → Bits 7 → ℚ) :
    avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg (f i) := by
  unfold avg
  rw [sum_comm,sum_div]

end Target

#print axioms Target.win_mean
#print axioms Target.zero_mean
#print axioms Target.first_mean
#print axioms Target.mean_sum
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
