import Uniform2754ChainServiceNewLow0
import Uniform2754ChainServiceNewLow1
import Uniform2754ChainServiceNewLow2
import Uniform2754ChainServiceNewTariff
import Uniform2754ChainServiceNewCap

namespace Uniform2753.Service.Fee.Ordinary
open Alias29.SearchCost Uniform2754.Calls (R rate_one)
open Uniform2753.Service.Tariff (fee Sr)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option Elab.async false

def invoice (i : Fin 3) : ℕ :=
  ![Low0.bill.R,Low1.bill.R,Low2.bill.R] i

theorem paid (i : Fin 3) : Paid R i ((invoice i:ℝ)/S) := by
  fin_cases i
  · exact Low0.price
  · exact Low1.price
  · exact Low2.price

theorem lowBase (i : Fin 3) : (invoice i:ℝ)/S ≤ 160 := by
  apply baseCap
  fin_cases i <;> decide +kernel

theorem margin (i : Fin 3) :
    (invoice i:ℝ)/S + 1/2^24 ≤ (Sr (i.val+1):ℝ) * R ^ fee i.val := by
  have h := root_pay (R:=invoice i) (m:=2^40) (sr:=Bridge.newSR (i.val+1))
    (n:=fee i.val) (zero_le_one.trans rate_one) zS_rate.2
    (by fin_cases i <;> decide +kernel) (by fin_cases i <;> decide +kernel)
  rw [show ((2^40:ℕ):ℝ)/S = 1/2^24 by norm_num [S]] at h
  unfold Sr
  push_cast
  exact h

#print axioms paid
#print axioms margin
end
end Uniform2753.Service.Fee.Ordinary
