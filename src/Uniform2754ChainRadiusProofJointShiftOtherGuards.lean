import Alias29ContactsPairGatherCap
namespace Alias29.PairLite
set_option maxHeartbeats 72000000
set_option maxRecDepth 18000
section
def fullCheck (u b d : Nat) :=
  allUp (fun k => allUp (fun e => allUp (fun l =>
    decide (limit u b k e l true<2^768 ∧ limit u b k e l false<2^768))
    (min d (28-k)-e)) (min d (28-k))) 28

theorem full40 : fullCheck 16 2 28 = true := by decide +kernel
#print axioms full40
end

theorem full00 : fullCheck 16 0 28 = true := by decide +kernel
theorem full10 : fullCheck 16 1 28 = true := by decide +kernel
theorem full20 : fullCheck 32 1 28 = true := by decide +kernel
theorem full30 : fullCheck 64 1 28 = true := by decide +kernel
#print axioms full30
end Alias29.PairLite
