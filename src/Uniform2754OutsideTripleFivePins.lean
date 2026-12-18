import Uniform2754OutsideTripleFiveOffers
import Uniform2754OutsideTripleLoadBandSynthetic
import Uniform2754OutsideTripleExceptionSynthetic
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch Function Tensor Parity
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
variable {n : ℕ} {k : Fin 3} {j : ℕ} {r : Ticket} {W : Bucket n → ℚ}

theorem syntheticPins (v : Names n) (F : Finset (Fin n))
    (gen : Triple.near v.1 = 1)
    (turn : (Event.path k r).dir (j+1) = (firstFrame k r j).turnBit false)
    (nn : ∀ a,0 ≤ W a)
    (rates : remainingRates k (j+1) r W (insert (v.2 2) F))
    (hj : j ≤ 27) (hn : n ≤ 28) :
    mass W (fun a => pins j k a r v ∧ repair (j+1) k n a r ∧ allUsed k (j+1) r F a) ≤
      (13:ℚ)^heavy F.card * (1/128+grant F.card) *
        mass W (synthEvent k (j+1) r F (v.2 2)) := by
  have m := syntheticOffers F (v.2 2) nn rates (by omega) hn
  refine le_trans ?_ (m.trans (mul_le_mul_of_nonneg_right
    (Parity.slot _ (by norm_num)) (sum_nonneg fun _ _ => ite_nonneg (nn _) le_rfl)))
  unfold mass
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    have e : synthEvent k (j+1) r F (v.2 2) a := ⟨syntheticFar h.1 gen turn,h.2.2⟩
    rw [if_pos (And.intro h.2.1 e)]
  split
  · exact nn _
  exact le_rfl

#print axioms syntheticPins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
