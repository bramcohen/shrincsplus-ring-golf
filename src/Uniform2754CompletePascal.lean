import Uniform2754CompleteFactored
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j B q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

/-- Increasing the number of opened slots adds one Bernoulli factor.
Scale before adding so the identity holds in natural numbers. -/
theorem release_succ (d i o t : ℕ) (hi : i ≤ o) (ht : t < n) :
    radix (decide (d=32)) * releaseFactor n d i (o+1) (t+1) =
      radix (decide (d=32)) * releaseFactor n d i o (t+1) +
      releaseFactor n d i o t := by
  have h : o+1-i = o-i+1 := by omega
  have p : n-t = n-(t+1)+1 := by omega
  simp only [releaseFactor,h,Nat.choose_succ_succ]
  rw [p,pow_succ]
  ring

theorem xTerm_succ (n d : ℕ) (U : Grid) (o r x y D g i u : ℕ) (hi : i ≤ o) :
    radix (decide (d=32)) * xTerm n d U (o+1) r x y D g i u =
      radix (decide (d=32)) * xTerm n d U o r x y D g i u +
      xTerm n d U o (r+1) x y D g i u := by
  by_cases fit : i+u+x+y+D ≤ n
  case neg => simp [xTerm,fit]
  by_cases group : CompletePolicy.penalty (u+y+D)=g
  case neg => simp [xTerm,group]
  rcases lt_trichotomy u r with h | h | h
  · simp [xTerm,show ¬ r ≤ u by omega,show ¬ r+1 ≤ u by omega]
  · subst u
    simp [xTerm,releaseFactor]
  simp only [xTerm,fit,group,h.le,show r+1 ≤ u by omega,true_and,if_true]
  have step := release_succ (n:=n) d i o (u-(r+1)) hi (by omega)
  rw [show u-(r+1)+1=u-r by omega] at step
  rw [mul_left_comm,step]
  ring

theorem xRow_succ (n d : ℕ) (U : Grid) (o r x y D g i : ℕ) (hi : i ≤ o) :
    radix (decide (d=32)) * xRow n d U (o+1) r x y D g i =
      radix (decide (d=32)) * xRow n d U o r x y D g i +
      xRow n d U o (r+1) x y D g i := by
  simp only [xRow,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun u _ => xTerm_succ n d U o r x y D g i u hi

theorem xRow_start (n d : ℕ) (U : Grid) (r x y D g i : ℕ) (hr : r ≤ n) :
    xRow n d U i r x y D g i =
      if i+r+x+y+D ≤ n ∧ CompletePolicy.penalty (r+y+D)=g then
        U ⟨i,r,x,y,D⟩ * radix (decide (d=32))^n else 0 := by
  rw [xRow,sum_eq_single_of_mem r (show r ∈ small n from mem_range.mpr (Nat.lt_succ_of_le hr))]
  · simp [xTerm,releaseFactor]
  intro u _ ne
  by_cases h : r ≤ u
  · have t : 0 < u-r := by omega
    simp [xTerm,releaseFactor,Nat.choose_eq_zero_of_lt t]
  simp [xTerm,h]

#print axioms xRow_succ

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
