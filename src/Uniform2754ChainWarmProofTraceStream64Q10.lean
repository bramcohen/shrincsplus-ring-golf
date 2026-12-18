import Uniform2754ChainWarmProofTraceStream64Q10S5
namespace WarmCore.Intake.Light.Stream.Stream64Q10
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [3523712869908107468727212994884009012,409702164134825535200426357303166215,11486789912176930871727636306209462,49999079191569921328315060549226,98107924488725121109210975625,71058190834918431646513727,0,0,0,0,0]
def wild := [1714894201357850801031497468,1706274218459878904669211011,1163248211392244280408985240,810006527260753145221821580,292287973749803688994639589,38968672654921927860033968,76143051581449877821269,33423678692895267598,9320152739641759,6779614960430,55062134564]
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 11).map (gross (eligible (s.state 6)) 10) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 11).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
