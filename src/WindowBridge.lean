import Assessment
import Integration

namespace Short2755.Assessment
open Windows Coverage Joint
set_option exponentiation.threshold 100000
set_option maxHeartbeats 3000000

/-- Quantities still to be proved for the candidate distribution. -/
structure Evidence (stress : Bool) (w : Row) where
  r : Raw
  l : ℚ
  fit : Fits (r.norm l) (ceiling stress w)
  light : acc*r.path D*2^127 ≤ acc*r.heavyM*2^127+l

def pricedRaw {stress : Bool} {w : Row} (i : Evidence stress w) :=
  pad i.r (ceiling stress w)

/-- The relaxed schedule removes the factor of 32 only at cap 1024.
These are numerical checks on the reference data. -/
def Moments (stress : Bool) (data : Second.Data) (w : Row) : Prop :=
  letI := data
  Second.NW = w.cap ∧
  (if stress then 32 else if w.cap = 1024 then 1 else 32) * Second.m2C = w.second ∧
  Second.m2X 1 Second.xM ≤ Second.m2C ∧
  Second.m2X 2 Second.xM ≤ 5*Second.m2C ∧
  c + acc*(Second.mt 2 + Second.last 2 + Second.fire/acc) ≤ 3*c

theorem moments (stress : Bool) (w : Row) (hw : w ∈ schedule stress) :
    ∃ data, Moments stress data w := by
  cases stress
  · change w ∈ Relaxed.relaxedG :: tightTable.tail at hw
    rcases List.mem_cons.mp hw with rfl | ht
    · refine ⟨Second.dataG, Relaxed.momentsG.1, ?_, Second.checkG.2.2⟩
      change 1 * @Second.m2C Second.dataG = Relaxed.relaxedG.second
      exact (one_mul _).trans Relaxed.secondG.symm
    · obtain ⟨data,h⟩ := Second.allGood w (List.mem_of_mem_tail ht)
      have hn : w.cap ≠ 1024 := by
        simp [tightTable] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
      refine ⟨data,h.1,?_,h.2.2⟩
      simp only [Bool.false_eq_true, if_false, hn]
      exact h.2.1
  · exact Second.allGood w hw

/-- The game reduction and both genuine rate estimates remain hypotheses.
The ceiling, padding, moment arithmetic and window selection are discharged here. -/
theorem windowBound (stress : Bool) (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (inputs : ∀ w ∈ schedule stress, Evidence stress w)
    (rates : ∀ w (hw : w ∈ schedule stress), w.lo ≤ q → q ≤ w.hi →
      (inputs w hw).r.muLo ≤ (pricedRaw (inputs w hw)).muLo →
      priceOK w (pricedRaw (inputs w hw)) D →
      ∀ data : Second.Data, Moments stress data w →
      ∃ t e : ℚ, p ≤ combined q t e ∧
        t ≤ tier * (q * tape w) + 2/2^160 ∧ e ≤ q * early w) :
    p ≤ q / 2^127 := by
  have rows : ∀ w ∈ schedule stress, w.lo ≤ q → q ≤ w.hi →
      ∃ t e : ℚ, p ≤ combined q t e ∧
        t ≤ tier * (q * tape w) + 2/2^160 ∧ e ≤ q * early w := by
    intro w hw hl hh
    let i := inputs w hw
    obtain ⟨hm,hp⟩ := fitBand stress w hw i.r i.l i.fit i.light
    obtain ⟨data,hd⟩ := moments stress w hw
    exact rates w hw hl hh hm hp data hd
  cases stress
  · exact Relaxed.fromRates q low high p rows
  · exact tightFromRates q low high p rows

#print axioms windowBound
end Short2755.Assessment
