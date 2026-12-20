import Uniform2754HighSourceOrderedEventOrdGuardEval
import Uniform2754HighSourceOrderedEventOrdGuardBound

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice

def certified (table q c : ℕ) : ℚ :=
  if c < 16 then (ceiling table ((q-29)*16+c) : ℚ) / 2^96 else 1

theorem certified_bound {table : ℕ} (ok : scanGuard table = true)
    (q : ℕ) (lo : 29 ≤ q) (hi : q ≤ 53) (c : ℕ) :
    guardRow q c ≤ certified table q c := by
  unfold guardRow certified
  split
  next hc =>
    let i := (q-29)*16+c
    have hu := scanEntry ok (i := i) (by unfold i; omega)
    have he : 29+i/16 = q := by unfold i; omega
    have hd : i%16 = c := by unfold i; omega
    rw [he,hd] at hu
    rw [evaluate_price,div_le_div_iff₀ (by unfold divisor; positivity) (by positivity)]
    unfold divisor
    have hh := (Int.cast_le (R := ℚ)).mpr hu
    push_cast at hh ⊢
    rw [show (2:ℚ)^96 = 79228162514264337593543950336 by norm_num]
    simpa only [mul_assoc,i] using hh
  exact le_rfl

theorem certified_exit {table : ℕ} (ok : scanGuard table = true)
    (k : Fin 3) (q : ℕ) (lo : 29 ≤ q) (hi : q ≤ 53)
    (V : ℕ → ℕ → ℚ) (h : ∀ c ≤ 16, certified table q c ≤ V 11 c) :
    exitChecks k q V 11 (guardPay k) :=
  guard_exit k q V fun c hc => (certified_bound ok q lo hi c).trans (h c hc)

#print axioms certified_exit
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
