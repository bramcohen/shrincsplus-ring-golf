import Uniform2754CompletePoolBins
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

local instance : DecidableEq Coins.Account := Classical.typeDecidableEq _

theorem debitAt (N B s : ℕ) (d : ℚ) (p : Lane) (h : Bool)
    (same : p = .centered ↔ h = true) :
    Density.debit N (siteAccount B s (d*2^46) h) s p d =
      if p = .none then (N : ℚ) else d * 2^46 := by
  cases h with
  | true =>
    have e := same.mpr rfl
    subst p
    have no : Account.far (.ordinary (.center (d * 2^46))) (Account.earliest s .centered) = false := by
      apply Bool.eq_false_iff.mpr
      intro k
      exact Account.due k
    simp only [Density.debit,siteAccount,if_true,reduceCtorEq,ite_self,if_false,
      reserve,Account.price,no,Bool.false_eq_true,Account.fee,Credit.fee]
  | false =>
    by_cases e : p = .none
    · subst p
      simp [Density.debit,siteAccount,reserve,settle]
    simp [Density.debit,siteAccount,e]

def startProduct (B s : ℕ) (d : Fin n → ℚ) (S : Fin n → Finset Seed)
    (t : Tape) (a : Lanes n) :=
  ∏ i, if a i = .none then ((Density.poolAt B s (S i) t false).card : ℚ) else d i * 2^46

theorem poolStart (B s : ℕ) (d : Fin n → ℚ) (S : Fin n → Finset Seed)
    (t : Tape) (H : Fin n → Bool) (a : Lanes n) (ha : a ∈ startSet H) :
    startFee d (fun i => Density.poolAt B s (S i) t (H i))
      (fun i => siteAccount B s (d i * 2^46) (H i)) s a =
      startProduct B s d S t a := by
  unfold startFee Density.total startProduct
  apply prod_congr rfl
  intro i _
  have same := (mem_filter.mp ha).2 i
  rw [debitAt _ _ _ _ _ _ same]
  split
  · rename_i e
    have cold : H i = false := Bool.eq_false_iff.mpr (fun h => by
      have p := same.mpr h
      rw [e] at p
      contradiction)
    dsimp only
    rw [cold]
  rfl

theorem poolRate_eq (B s : ℕ) (d : Tape → Fin n → ℚ) (S : Tape → Fin n → Finset Seed)
    (H : Fin n → Bool) (L : ℕ → Rolling.Step) :
    poolRate B s d S H L = avg (fun t => ∑ a ∈ startSet H,
      startProduct B s (d t) (S t) t a * rescale (rolled L) s a) := by
  unfold poolRate densityRate
  apply congrArg avg
  funext t
  exact sum_congr rfl fun a ha => congrArg (· * rescale (rolled L) s a)
    (poolStart B s (d t) (S t) t H a ha)

def states (n : ℕ) : Finset (Lanes n) :=
  Fintype.piFinset fun _ => ({.centered,.a,.b,.c,.d,.none} : Finset Lane)

def flags (a : Lanes n) (i : Fin n) := decide (a i = .centered)

theorem startFiber (H : Fin n → Bool) : startSet H = (states n).filter fun a => flags a = H := by
  ext a
  rw [startSet,states,mem_filter,mem_filter]
  apply and_congr Iff.rfl
  constructor
  · intro h
    funext i
    apply Bool.eq_iff_iff.mpr
    simpa only [flags,decide_eq_true_eq] using h i
  intro h i
  rw [← h,flags,decide_eq_true_eq]

theorem sumPool (B s : ℕ) (d : Tape → Fin n → ℚ) (S : Tape → Fin n → Finset Seed)
    (L : ℕ → Rolling.Step) :
    (∑ H, poolRate B s d S H L) = avg (fun t => ∑ a ∈ states n,
      startProduct B s (d t) (S t) t a * rescale (rolled L) s a) := by
  simp_rw [poolRate_eq,startFiber]
  rw [← meanSpl]
  apply congrArg avg
  funext t
  exact sum_fiberwise_of_maps_to (fun a _ => mem_univ (flags a)) _

#print axioms poolRate_eq
#print axioms sumPool
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
