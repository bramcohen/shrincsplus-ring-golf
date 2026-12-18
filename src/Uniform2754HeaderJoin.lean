import Uniform2754HeaderForecast
import Alias29ExternalFees
namespace Short2755.Primary.RootGame.Alias29.Draw2754
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch
open _root_.Alias29.U2754.Digest
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

def headerReserve : ℚ := 157263/10^12

theorem conservative : (22400:ℚ) ≤ cap ∧ headerReserve ≤ ratio/10^6 := by decide +kernel

theorem joined {B I K : Type} [Fintype B] [Fintype I] [Fintype K]
    {q : ℕ} (t : Trial I q) {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG)
    (x : Place → I → ℚ) {a d : ℚ} (total : a+d ≤ cap) (hd : d ≤ 3200)
    (nn : ∀ j i, 0 ≤ x j i) (ν : Law K) (m : K → Mask (Fin 512))
    (g : Load.Grid B) (localLaw : Load.TableLaw g)
    (carry : K → Carry)
    (ordinary : replay localLaw w ν m t.tape.toLaw x carry)
    (mean : ratio*g.sumFee Load.linearFee ≤ 40000/10^6)
    (regular : ratio*g.sumFee Load.directFee + headerReserve ≤ a/10^6)
    (c : Load.Charges) (high : ratio*(c.pooledCost + 2/10^16) ≤ d/10^6)
    (big : Load.HighLaw c) (y : Place → I → ℚ)
    (large : highReplay big w ν m carry t.tape.toLaw y)
    (e : Place → I → ℚ)
    (hdr : ∀ j, t.tape.ev (e j) ≤ ν.ev fun k =>
      batch (Draw2754.conditionalDraw (m k) (carry k)) (readHeader (m k) j)
        (2^40+w.cap) (fun _ => 0) default)
    (point : ∀ i, t.tape.mx i ≤ max Alt131.c (sumAt (liftScore x) i / 2^127) +
      (sumAt (liftScore y) i + sumAt e i)/2^127)
    (he : t.tape.ev (terminalCost t.count.n w t.earlyScore) ≤ q*PrefixMean.fee w)
    (p : ℚ) (pay : p ≤ t.tape.cost q + t.tape.ev (terminalCost t.count.n w t.earlyScore)) :
    CellChoice.Prefix.loaded q p ≤ q*(1/2^127) := by
  have hw : w ∈ tightTable := by
    change w ∈ AllRows.rows.map Prod.fst
    exact List.mem_map.mpr ⟨(w,r),h,rfl⟩
  let other := fun i => (sumAt (liftScore y) i + sumAt e i - headerReserve)/2^127
  refine fromDraws t h low edge x total hd nn ν m g localLaw carry ordinary mean other
    headerReserve headerReserve (le_mul_of_one_le_left (by decide +kernel) (windowSchedule w r h).1)
    ?_ regular c high big y large ?_ he p pay
  · intro i
    refine (point i).trans_eq ?_
    unfold other sumAt
    ring
  have b : t.tape.ev (sumAt e) ≤ headerReserve := header_forecast w hw ν m carry _ _ hdr
  unfold other
  rw [RootGame.div,RootGame.sub,RootGame.add,RootGame.const]
  linarith only [b,External.fire_nonneg w hw]
#print axioms joined
end
end Short2755.Primary.RootGame.Alias29.Draw2754
