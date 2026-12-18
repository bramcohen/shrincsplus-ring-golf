import Uniform2754ChainWarmProofTraceCover
import Uniform2754ChainWarmProofTraceCarry
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

namespace Narrow
open _root_.Uniform2754.Small.Packed (limb polynomial_limb)
open _root_.Uniform2754.ChainRimPack
namespace Carry

open WarmCore

theorem roundBelow {a b c d y : ℕ} (h : (a-b)*2^500 ≤ y*d)
    (hc : 0<c) (hd : 0<d) :
    upwards (((a:ℤ)-b)*c) (d*c) (2^500) ≤ y := by
  have ec : (((a:ℤ)-b)*c).toNat ≤ (a-b)*c := by
    have e : (a:ℤ)-b ≤ (↑(a-b:ℕ):ℤ) := by omega
    have e' := mul_le_mul_of_nonneg_right e (Int.natCast_nonneg c)
    rw [←Nat.cast_mul] at e'
    omega
  have e : (((a:ℤ)-b)*c).toNat * 2^500 ≤ y*(d*c) := by
    refine (Nat.mul_le_mul_right _ ec).trans ?_
    rw [Nat.mul_right_comm,←Nat.mul_assoc y d]
    exact Nat.mul_le_mul_right c h
  unfold upwards
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by positivity),Nat.succ_mul]
  have : 0<d*c := by positivity
  omega

theorem factor {q m t : ℕ} (w : ℕ) (h : m+t≤q) :
    unitScale w q m t = WarmCore.den (radix w) q m t * (q.choose t * (q-t).choose m) := by
  unfold unitScale WarmCore.den
  rw [mul_pow (16*radix w) 4096 (m+t),←mul_assoc,←pow_add,show q-m-t+(m+t)=q by omega]
  ring

theorem pairBound {P Q : Catalogue} {k m t q w v : ℕ} {i : Fin 16}
    (h : k+m+t=q) (hq : q≤28) (ok : ∀ j, admissible (P j)) (oq : ∀ j, admissible (Q j))
    (pass : WarmCore.checkAt (toBook P) (toBook Q) v (radix w) q k m t i = true)
    {j : ℕ} (hj : j≤q) (z : Bool) (hz : z=true → j≠q) :
    splitPrice P Q (decide (t=0)) w (2^500) q m t j i z ≤
      WarmCore.amount v (2*i.val*(q+1)+2*j+(if z then 1 else 0)) := by
  unfold WarmCore.checkAt at pass
  have e := WarmCore.bothRead pass (Nat.lt_succ_of_le hj)
  have hs : decide (t=0)=true → t=0 := by simp
  have hc : 0 < q.choose t * (q-t).choose m := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have hd : 0 < WarmCore.den (radix w) q m t := by
    have := (Paths.limits w).1
    unfold WarmCore.den
    positivity
  have ht : k+m+t≤28 := h.trans_le hq
  rw [splitPrice,numeratorEq P ok hq h hj _ hs,numeratorEq Q oq hq h hj _ hs,
    proj _ _ _ _ _ ht ok,proj _ _ _ _ _ ht oq,factor w (by omega)]
  cases z
  · have e0 := e.1
    rw [groupOne _ _ _ _ _ _ ht ok,groupOne _ _ _ _ _ _ ht ok] at e0
    exact roundBelow e0 hc hd
  have e1 := e.2 (hz rfl)
  rw [groupPlus _ _ _ _ _ _ _ _ ht oq ok,groupPlus _ _ _ _ _ _ _ _ ht oq ok] at e1
  simp only [lane,laneScale,if_true]
  have regroup (a b c d : ℕ) : ((a:ℤ)-b)-((c:ℤ)-d) = (↑(a+d:ℕ):ℤ) - ↑(b+c:ℕ) := by omega
  rw [←sub_mul,regroup,mul_comm _ (2:ℕ),←mul_assoc (2:ℕ)]
  exact roundBelow e1 hc (by positivity)
#print axioms pairBound

theorem singleBound {P : Catalogue} {k m t q w v : ℕ} {i : Fin 16}
    (h : k+m+t=q) (hq : q≤28) (ok : ∀ j, admissible (P j))
    (pass : WarmCore.finalAt (toBook P) v (radix w) q k m t i = true)
    {j : ℕ} (hj : j≤q) :
    finalCost P w (2^500) q m t j i ≤ WarmCore.amount v (i.val*(q+1)+j) := by
  unfold WarmCore.finalAt at pass
  have e := WarmCore.oneRead pass (Nat.lt_succ_of_le hj)
  have hc : 0 < q.choose t * (q-t).choose m := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have hd : 0 < WarmCore.den (radix w) q m t := by
    have := (Paths.limits w).1
    unfold WarmCore.den
    positivity
  have ht : k+m+t≤28 := h.trans_le hq
  rw [finalCost,numeratorEq P ok hq h hj _ (by simp),proj _ _ _ _ _ ht ok,factor w (by omega)]
  rw [groupOne _ _ _ _ _ _ ht ok,groupOne _ _ _ _ _ _ ht ok] at e
  exact roundBelow e hc hd

#print axioms singleBound
