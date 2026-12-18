import Uniform2754ChainRepairGapCharge
import Uniform2754ChainRepairGapRoot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
variable (k : Fin 3)
theorem rootMoment (S : Finset (Fin n)) :
    avg (fun x : Ticket => ∑ M : Fin n → Mode 0,
      probability (history (fun i => track k x 0 (M i))) * ∏ i∈S,HighSource.multiplier 0 (M i)) ≤
    marked k S := by
  apply avgMono
  intro x
  refine le_trans (le_of_eq ?_) (avgMono (oneRoot k x S))
  rw [avgSeries]
  exact sum_congr rfl fun M _ => by unfold probability avg;rw [div_mul_eq_mul_div,sum_mul]

theorem firstMoment (n b : ℕ) :
    avg (recordFee k n 0 b) ≤ 2*initialRate topHist 8 (Event.width k) n b (degreeScale k.val 1) := by
  rw [←orderedEq]
  let P := (univ : Finset (Fin n)).powersetCard b
  let v (x : Ticket) (S : Finset (Fin n)) :=
    ∑ M : Fin n → Mode 0,probability (history (fun i => track k x 0 (M i))) *
      ∏ i∈S,HighSource.multiplier 0 (M i)
  let Z := 2*(b.factorial:ℚ)*(degreeScale k.val 1/2048)^b
  have f (x : Ticket) : recordFee k n 0 b x=Z*∑ S∈P,v x S := by
    unfold recordFee v
    conv_rhs => rhs;rw [sum_comm]
    rw [mul_sum]
    refine sum_congr rfl fun M _ => ?_
    have e : (fun i => singleFee k 0 (M i)) =
        fun i => HighSource.multiplier 0 (M i)*(degreeScale k.val 1/2048) := rfl
    rw [e,scaleProd,orderedCost,subsetCost,←mul_sum]
    unfold Z P
    ring
  rw [show recordFee k n 0 b=(fun x => Z*∑ S∈P,v x S) from funext f,avgTimes]
  have u : avg (fun x => ∑ S∈P,v x S)=∑ S∈P,avg (fun x => v x S) := by
    unfold avg;rw [sum_comm,sum_div]
  rw [u]
  have z : 0 ≤ Z := by have h : 1 ≤ degreeScale k.val 1 := le_max_left ..;unfold Z;positivity
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun S (_ : S∈P) => rootMoment k S)) z).trans
    (le_of_eq ?_)
  unfold ordered Z P
  ring

theorem rootRoll (hn : 0<n) {i : Fin 63} (w : WindowPlan 0 i) (hw : w.depth ≤ 11) (b : ℕ) :
    let F := coarse k hn (by decide : 0<26) w hw
    RawGroups.rollup F.H (scaled F (coarseRate k hn (by decide : 0<26) w hw)) (mass F) b ≤
      2*initialRate topHist 8 (Event.width k) n b (degreeScale k.val 1) := by
  exact (collapsed (k:=k) hn (by decide : 0<26) w hw b).le.trans (firstMoment k n b)
#print axioms rootRoll
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

