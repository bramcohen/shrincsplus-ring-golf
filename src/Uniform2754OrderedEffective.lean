import Uniform2754OrderedStoppedPaid
import Uniform2754ChainOrderedProofNativePaid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Uniform2754.HighSource
open Reentry.Paired Reentry.Paired.Forest

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket atTime free live)


open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket)
local notation "creditS" => Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit


variable {b : Fin 11} {c : ℕ} {p : Fin 44} {m : Fin 9} {K : Type} [DecidableEq K]


def effectiveCoeff (p : Fin 44) (m : ℕ) :=
  if p=35 then stopCoeff p m else coefficient p m

theorem effectiveNN (p : Fin 44) (m a b : ℕ) : 0 ≤ effectiveCoeff p m a b := by
  unfold effectiveCoeff
  split
  · exact stopCoeffNN ..
  exact coefficientNN ..

def effectiveLine (p : Fin 44) (m : ℕ) (V : Multiset Rates) :=
  evaluate V (effectiveCoeff p m) m 0 0

def effectiveQuote (k : Fin 3) (p : Fin 44) (m : ℕ) (tag : Paired.Status → K)
    (g : Fin n → Paired.Status) :=
  effectiveLine p m ((groups tag g).map (ceilingRates k p.val 36 m tag))

theorem effectiveQuoteNN (k : Fin 3) (p : Fin 44) (m : ℕ) (tag : Paired.Status → K)
    (g : Fin n → Paired.Status) : 0 ≤ effectiveQuote k p m tag g := by
  unfold effectiveQuote effectiveLine effectiveCoeff
  split
  · exact stopAmountNN ..
  exact amountNN ..

theorem paidEffective (lo : 32 ≤ p.val) (hi : p.val < 36)
    (ord : ordered p m) (tag : Paired.Status → K) :
    Reentry.Paired.Forest.Single.Native.Paid k n 8 (p.val-32)
      (completeClass p.val (span p.val) (span_le p.val) m) (effectiveQuote k p (m.val+3) tag) := by
  by_cases e : p=35
  · subst p
    exact paidStopped ord tag
  have eq : 4*(8 : Fin 11).val+(p.val-32)=p.val := by change 32+_=p.val;omega
  have he : effectiveQuote (n:=n) k p (m.val+3) tag = quotation k p 36 (m.val+3) tag := by
    funext g
    unfold effectiveQuote effectiveLine effectiveCoeff
    rw [if_neg e]
    rfl
  rw [he]
  exact paidEarly lo hi eq (by omega) ord tag
#print axioms paidEffective
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
