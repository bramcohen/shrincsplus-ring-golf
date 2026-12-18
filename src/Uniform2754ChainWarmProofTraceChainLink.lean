import Uniform2754ChainWarmProofTraceChain
import Uniform2754ChainWarmProofTraceRootFast
import Uniform2754ChainWarmProofTraceWildApply
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 340000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward

namespace RoundedRates

namespace Direct

namespace Inverse

open WarmCore.Intake (Occupancy)
open RootRates (numeratorAt prior)
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 65536

def digit (l j F : ℕ) := wordLimb (RootRates.digits l (decide (F=1))) j
def root (u q early late : ℕ) := WarmCore.Intake.Flow.start digit u q early late

def choose (W : ℕ → Occupancy) : PolicyRow :=
  fun p s => decide (p=7 ∨ 0 < weight (W (6-p)) s)

theorem chosen {q p : ℕ} {W : ℕ → Occupancy} {s : Marked} (hp : p ≤ 6)
    (h : Machine.gate q (Limit.limit (choose W)) p s = true) :
    0 < weight (W (6-p)) s := by
  by_cases hs : Sound s q
  · by_cases ht : p<6
    · simp [Machine.gate,hs,Limit.limit,ht,Limit.constrain,choose,show p≠7 by omega] at h
      exact h.2
    simp [Machine.gate,hs,Limit.limit,ht,choose,show p≠7 by omega] at h
    exact h
  simp [Machine.gate,hs] at h

theorem exactRoot (u q early late : ℕ) (s : Marked)
    (h : 0 < weight (root u q early late) s) :
    up (numeratorAt u q (prior s)) (u^q*2^500) (2^192) ≤ weight (root u q early late) s := by
  simp only [root,weight,WarmCore.Intake.Flow.start,digit,Fallback.combEq,Fallback.chooseEq,
    numeratorAt,prior,parent,seedMass,up] at h ⊢
  split at h
  · omega
  · next e =>
      rw [if_neg e]
      split at h
      · omega
      · next e' => rw [if_neg e']

theorem firstRun (u q early late : ℕ) (W : ℕ → Occupancy) (V : Prices)
    (base : W 0 = root u q early late) :
    let S := Fast.run V u q (2^192) (choose W) 0
    ∀ s ∈ S.retained,S.fineWeight s ≤ weight (W 0) s := by
  intro S s hs
  obtain ⟨e,h,rfl⟩ := mem_image.mp hs
  have ok := (Bool.and_eq_true _ _).mp (mem_filter.mp h).2.1
  have a := chosen (by decide : 6 ≤ 6) ok.2
  change 0 < weight (W 0) _ at a
  rw [base] at a ⊢
  exact exactRoot _ _ _ _ _ a

theorem trimmed (W : ℕ → Occupancy) (q n cut : ℕ) (R : WarmCore.Intake.Bank)
    (hn : n<6) (step : W (n+1) = WarmCore.Intake.Flow.trim cut R) (s : Marked)
    (hk : Machine.gate q (Limit.limit (choose W)) (5-n) s = true) :
    cut ≤ priceOf R s := by
  have h := chosen (by omega : 5-n ≤ 6) hk
  rw [show 6-(5-n)=n+1 by omega,step] at h
  simp only [weight,WarmCore.Intake.Flow.trim] at h
  unfold priceOf
  split at h
  · omega
  · omega

theorem retained (u q early late : ℕ) (W : ℕ → Occupancy) (V : Prices)
    (hq : q ≤ 28)
    (base : W 0 = root u q early late)
    (steps : ∀ n < 6,
      let p := 5-n
      let a := denom u (index p)
      let b := numer u (index p)
      ∃ D A B cut, V u p = Fallback.fromBook D ∧ a+b ≤ 4096 ∧ 0<a ∧
        (∀ l ≤ min q 9,Fits (D l) (A l) (B l) l) ∧
        guards q a b (W n) A = true ∧
        W (n+1) = WarmCore.Intake.Flow.trim cut (rows q a b (W n) B))
    (n : ℕ) (hn : n ≤ 6) :
    let S := Fast.run V u q (2^192) (choose W) n
    ∀ s ∈ S.retained,S.fineWeight s ≤ weight (W n) s := by
  induction n with
  | zero => exact firstRun u q early late W V base
  | succ n ih =>
    obtain ⟨D,A,B,cut,e,hb,ha,fit,ok,nextW⟩ := steps n (by omega)
    let S := Fast.run V u q (2^192) (choose W) n
    have res := chain (k:=26) (d:=2^192) (u:=u) (p:=5-n) (by positivity) hq hb ha S
      (Fast.valid _ _ _ _ _ _) (W n) (ih (by omega))
      S.fallbackWeight (Limit.totals S.retained S.fineWeight) (fun _ _ => le_rfl)
      (fun _ _ => le_rfl) D A B _ fit ok (trimmed W q n cut _ (by omega) nextW)
    rw [Fast.run,e,nextW]
    exact res.1

#print axioms retained
