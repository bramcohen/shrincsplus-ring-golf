import Alias29ContactsPairGatherCap
namespace Alias29.PairLite
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000

def radiusCheck (u b d : Nat) :=
  allUp (fun k => allUp (fun e => allUp (fun l =>
    decide (limit u b k e l true<2^512 ∧ limit u b k e l false<2^512))
    (min d (28-k)-e)) (min d (28-k))) 28

theorem radius40 : radiusCheck 16 2 5 = true := by decide +kernel
#print axioms radius40
end Alias29.PairLite
