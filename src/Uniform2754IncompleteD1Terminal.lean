import Uniform2754IncompleteD1Tariff
import Uniform2754IncompleteD1ExactLayer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1


open LateCount.Full.Alive LateCount.Full.Alive.Prefix LateCount.Full.Alive.RankMask Layout
variable {q : ℕ} {j : Fin 44} {k : Fin 3} {a : RouteCase q j} {z : ℕ × ℕ}
variable {s : LateCount.Full.Alive.Prefix.State} {μ : Fin q → ℕ} {p : ℚ}

theorem rawPositive (pos : 0 < rawCharge k a z) :
    validRoute k a ∧ groupIndex k a = z := by
  have hit : groupIndex k a = z := by
    by_contra h
    simp [rawCharge,h] at pos
  refine ⟨?_,hit⟩
  by_contra h
  obtain ⟨u,hu⟩ := choicesExist k a
  have zero : chargeFor k a u = 0 := by
    unfold chargeFor releasedMass
    rw [illegalZero k a h,zero_mul]
  have e : bestCharge k a = 0 := le_antisymm
    (le_trans (inf'_le (chargeFor k a) hu) zero.le) (bestNN k a)
  simp [rawCharge,hit,e] at pos

def extraCost (k : Fin 3) (a : RouteCase q j) (u : Finset (Fin q)) :=
  ∏ i, extras k j.val (dummy a.1) (fun b => dummy (a.2.1 b))
    (lastDates k a) (fun b => decide (b ∈ u)) i

private theorem cancelFee (x y c d : ℚ) (hc : c ≠ 0) (hd : d ≠ 0) :
    x / d / c * y * c * d = x * y := by
  rw [mul_right_comm (x / d / c) y c,div_mul_cancel₀ _ hc,
    mul_right_comm (x / d) y d,div_mul_cancel₀ _ hd]

theorem rawTerminal (pos : 0 < rawCharge k a z)
    (core : LateCount.Full.Alive.Prefix.Core k (dummy a.1) (fun i => dummy (a.2.1 i))
      a.2.2 (j.val+1) s μ p)
    (seen : Recorded k (dummy a.1) (fun i => dummy (a.2.1 i)) a.2.2 (j.val+1) s)
    {u : Finset (Fin q)} (sub : u ⊆ recent k a) (hi : u.card ≤ highCount s) :
    rawCharge k a z ≤ p * extraCost k a u * payout z s := by
  obtain ⟨legal,hit⟩ := rawPositive pos
  obtain ⟨entry,center,flags⟩ := pathFacts legal (j.val+1)
  have count : s.count = (recent k a).card :=
    (core.counts.count.trans entry.count.symm).trans (pathCount k a legal)
  have same : s.flags = (endState k a).flags := by
    apply Nat.eq_of_testBit_eq
    intro i
    exact Bool.eq_iff_iff.mpr ((seen i).trans (flags i).symm)
  have height : highCount s = highCount (endState k a) := by
    unfold highCount
    rw [same,show s.center = (endState k a).center from core.center.trans center.symm]
  have eq : finalClass s = z := by
    rw [finalClass,count,height]
    exact hit
  rw [payout,if_pos eq,mul_one,rawCharge,if_pos hit]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (bestBelow k a sub (hi.trans_eq height)) (by positivity)) (by positivity)) ?_
  unfold chargeFor releasedMass caseMass routeWeight
  unfold validRoute at legal
  rw [if_pos legal,cancelFee _ _ _ _ (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_right ((accrued_final _ _).trans core.rank.cost)
    (prod_nonneg fun i _ => zero_le_one.trans (releaseLarge _ _ _ _ _))

#print axioms rawTerminal
#print axioms rawPositive
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
