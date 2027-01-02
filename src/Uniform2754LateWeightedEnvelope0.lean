import Uniform2754LateWeightedEnvelope
import Uniform2754LateWeightedMoments0

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

theorem checkedEnvelopeDate0 : fullTestWith (fitsEnvelope moments0 0) 0 = true := by decide +kernel
theorem checkedEnvelopeDate1 : fullTestWith (fitsEnvelope moments0 1) 1 = true := by decide +kernel
theorem checkedEnvelopeDate2 : fullTestWith (fitsEnvelope moments0 2) 2 = true := by decide +kernel

private theorem part0 : partWith (fitsEnvelope moments0 3) 3 ((walks 0 1).getD 0 {}) = true := by decide +kernel
private theorem part1 : partWith (fitsEnvelope moments0 3) 3 ((walks 0 1).getD 1 {}) = true := by decide +kernel
private theorem part2 : partWith (fitsEnvelope moments0 3) 3 ((walks 0 1).getD 2 {}) = true := by decide +kernel
private theorem part3 : partWith (fitsEnvelope moments0 3) 3 ((walks 0 1).getD 3 {}) = true := by decide +kernel
private theorem part4 : partWith (fitsEnvelope moments0 3) 3 ((walks 0 1).getD 4 {}) = true := by decide +kernel
private theorem part5 : partWith (fitsEnvelope moments0 3) 3 ((walks 0 1).getD 5 {}) = true := by decide +kernel
private theorem part6 : partWith (fitsEnvelope moments0 3) 3 ((walks 0 1).getD 6 {}) = true := by decide +kernel
private theorem part7 : partWith (fitsEnvelope moments0 3) 3 ((walks 0 1).getD 7 {}) = true := by decide +kernel
private theorem part8 : partWith (fitsEnvelope moments0 3) 3 ((walks 0 1).getD 8 {}) = true := by decide +kernel
private theorem part9 : partWith (fitsEnvelope moments0 3) 3 ((walks 0 1).getD 9 {}) = true := by decide +kernel

theorem checkedEnvelopeDate3 : fullTestWith (fitsEnvelope moments0 3) 3 = true := by
  change ((walks 0 1).all (partWith (fitsEnvelope moments0 3) 3)) = true
  have eq : walks 0 1 = [(walks 0 1).getD 0 {},
      (walks 0 1).getD 1 {},
      (walks 0 1).getD 2 {},
      (walks 0 1).getD 3 {},
      (walks 0 1).getD 4 {},
      (walks 0 1).getD 5 {},
      (walks 0 1).getD 6 {},
      (walks 0 1).getD 7 {},
      (walks 0 1).getD 8 {},
      (walks 0 1).getD 9 {}] := by decide +kernel
  rw [eq]
  simp only [List.all_cons,List.all_nil,part0,part1,part2,part3,part4,part5,part6,part7,part8,part9,Bool.and_self]

#print axioms checkedEnvelopeDate0
#print axioms checkedEnvelopeDate1
#print axioms checkedEnvelopeDate2
#print axioms checkedEnvelopeDate3
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
