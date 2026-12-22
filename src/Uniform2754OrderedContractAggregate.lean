import Uniform2754OrderedContractBudget
import Uniform2754OrderedContractFold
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

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

variable {G d : ℕ}

open Reentry.Uniform2754.HighSource.Rolling

open Colors CarrierPaid CarrierRolled CarrierAccept

namespace CensusSum

attribute [local instance] laneFinite
namespace Contract

open _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional
open Reentry.Uniform2754.HighSource.OrderedViews (template_fits)

variable (st : Fin n → Status) (j lag : ℕ)
    (A : Book n (j+1+lag)) (C : Book (n+1) (j+1+lag))

def bankEntry (shape : List Tile) : Table :=
  if h : 0 < shape.length then
    let last : Fin shape.length := ⟨shape.length-1,Nat.sub_lt h Nat.one_pos⟩
    tileTable last j lag (shape.get last).1 A C
  else 0

def bank (h m : ℕ) : Table :=
  ∑ shape ∈ templates h m, bankEntry j lag A C shape

def slotPair (m : ℕ) (z : Status) : ℚ × Op :=
  (sliceFee (j+1) lag m z,
    (Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit z : ℚ)⁻¹ •
      helper j lag z)

theorem slot_fold (m : ℕ) :
    slotOperator st j lag m =
      (((List.finRange n).map fun a => slotPair j lag m (st a)).foldr includeSlot emptySlots) m := by
  let w := fun a => (Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit
    (st a) : ℚ)
  let r := fun a => row (statusChoice j lag (st a))
  have e := tally_fold (fun a => sliceFee (j+1) lag m (st a)) _
    (adjusted_commute w r) (List.finRange n) (List.nodup_finRange n)
  rw [List.toFinset_finRange] at e
  exact congrFun e m

/-- The same operator acts on every template of a given size. -/
theorem aggregate (h m : ℕ) (hm : 0 < m) :
    (∑ shape ∈ templates h m, templatePrice st j lag A C shape) =
      (m.factorial:ℚ) * slotOperator st j lag m (bank j lag A C h m) ⟨0,0,0,0,0⟩ := by
  rw [bank,map_sum,Finset.sum_apply,mul_sum]
  refine sum_congr rfl fun shape hs => ?_
  have len := (template_fits hs).1
  have pos : 0 < shape.length := len.symm ▸ hm
  simp only [templatePrice,bankEntry,dif_pos pos]
  subst m
  rfl

#print axioms aggregate
#print axioms slot_fold
end Contract
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
