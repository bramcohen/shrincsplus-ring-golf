import HeavyColumnPay2752
import Uniform2752LargeCut

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace GuardPower.Exchange


open _root_.Short2755.Primary.RootGame.Alias29
open Contacts PhysicalRanks Reentry
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

variable {L : Type} [Fintype L] [DecidableEq L] {c n : ℕ} (k : Fin 3)
  (w : ((Unit ⊕ L) → Ticket) → ℚ) (d : Fin n → ↥shifts)
  (G : ListKey L c n → ChargeAt k (Unit ⊕ L))

theorem average_eq (h : Covers k w d G) :
    avg (fun v => ∑ g, charge k d G v g) =
      (∑ e ∈ canonical (L:=L) c n, tapeAvg k (G e)) *
        ((fixed 0 c d : ℚ) / 1020^(1+c+n)) := by
  simp_rw [charge_sum]
  rw [avg_fsum,sum_mul]
  refine sum_congr rfl fun e he => ?_
  rw [raw_mean k (names e) (G e) (testColumn 0 d) (h.stable e he),test_avg]

abbrev Trials (L : Type) := (Unit ⊕ L) → Ticket

theorem average_bound (h : Covers k w d G) (K : ℚ) (r : ℕ)
    (cap : ∑ e ∈ canonical (L:=L) c n, tapeAvg k (G e) ≤ K * ((r:ℚ)/2048)^n) :
    (∑ v, ∑ g, charge k d G v g / (Fintype.card (Trials L) : ℚ)) ≤
      fixedRate 0 K c r d := by
  simp only [← sum_div]
  change avg (fun v => ∑ g, charge k d G v g) ≤ _
  rw [average_eq k w d G h]
  refine (mul_le_mul_of_nonneg_right cap (by positivity :
    0 ≤ (fixed 0 c d : ℚ) / 1020^(1+c+n))).trans_eq ?_
  unfold fixedRate
  ring

def guarded := avg fun v => if Guard (helper k v) (target k v) then w v else 0

theorem guarded_eq : guarded k w =
    guardedMass univ (helper k) (target k)
      (fun v => w v / (Fintype.card (Trials L) : ℚ)) := by
  simp only [guarded,avg,guardedMass,sum_div,ite_div,zero_div,Trials]

#print axioms average_eq
#print axioms average_bound
#print axioms guarded_eq
end GuardPower.Exchange
end
end Uniform2752.Heavy.Middle
