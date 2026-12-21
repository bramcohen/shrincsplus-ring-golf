import Uniform2754ChainLateProofRestartSite

/-! Three outcomes for the pending pair. Average over the new target
direction and the two helper directions. A rebate removes the outer fee. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover

def innerGap (a c d : Bool) := pairGap a a a c d
def outerGap (a c e : Bool) := pairGap a a (!a) c e

theorem pendingOffsets : ∀ a c d e : Bool,
    innerGap a c d = (if c = a then 1 else 0) + (if d = a then 0 else 1) ∧
    outerGap a c e = (if c = a then 3 else 2) + (if e = a then 0 else 1) := by
  decide +kernel

def outcome (a c d : Bool) : Fin 3 :=
  if c = a then 0 else if d = a then 2 else 1

def paidPair (a rebate c d e : Bool) : ℕ :=
  releaseFee (innerGap a c d).natAbs *
    (if rebate then 1 else releaseFee (outerGap a c e).natAbs)

def pairCost (a rebate : Bool) (f : Fin 3 → ℚ) (c d e : Bool) :=
  (paidPair a rebate c d e : ℚ) * f (outcome a c d)

theorem pairMean (a rebate : Bool) (f : Fin 3 → ℚ) :
    avg (fun c => avg (fun d => avg (pairCost a rebate f c d))) =
      (if rebate then 3/4 else 3) * f 0 +
      (if rebate then 1/4 else 3/4) * (f 1 + f 2) := by
  cases a <;> cases rebate <;>
    norm_num [avg,Fintype.sum_bool,pairCost,paidPair,innerGap,outerGap,pairGap,
      shift,releaseFee,outcome] <;> ring

#print axioms pairMean
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
