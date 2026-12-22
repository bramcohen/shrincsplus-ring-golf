import Uniform2754OrderedContractSeparate
import Uniform2754OrderedRunCost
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

variable {shape : List Tile} (f : Fin shape.length ↪ Fin n) (last : Fin shape.length)
    (st : Fin n → Status) (j lag g : ℕ)
    (A : Book n (j+1+lag)) (C : Book (n+1) (j+1+lag))

def carrierTable (test : Bool → Prop) (fee : Lane → ℚ) : Table :=
  compose shape.length (pins last j lag (g+1)) (advance (select test fee) (costTable C))

def finalTable : Table :=
  if lag ≤ g then carrierTable last j lag g C (fun b => b=true) (fun _ => 1) else
    ∑ b ∈ Iic (lag-g), (1/(2:ℚ)^depth (lag-g) b) •
      carrierTable last j lag g C (portionAccept (lag-g) b) (portionFee (lag-g) b)

def tileTable : Table :=
  (∑ d ∈ range (min g lag), (1/(2:ℚ)^(d+1)) •
    compose shape.length (pins last j lag g) (costTable A)) +
    (1/(2:ℚ)^min g lag) • finalTable last j lag g C

def remaining := compose n (outside f (fun a => helper j lag (st a)))

theorem carrier_eq (test : Bool → Prop) (fee : Lane → ℚ) :
    carrierRun (assigned f st j lag) (f last) j g C test fee =
      remaining f st j lag (carrierTable last j lag g C test fee) ⟨0,0,0,0,0⟩ :=
  separate f last st j lag (g+1) _

theorem final_eq :
    remainder (assigned f st j lag) (f last) j g lag C =
      remaining f st j lag (finalTable last j lag g C) ⟨0,0,0,0,0⟩ := by
  unfold remainder finalTable
  split
  · exact carrier_eq ..
  simp only [portionTotal,carrier_eq,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem tile_eq :
    total (assigned f st j lag) (f last) j g lag A C =
      remaining f st j lag (tileTable last j lag g A C) ⟨0,0,0,0,0⟩ := by
  unfold total prefixBill tileTable
  rw [final_eq,separate]
  simp only [map_add,map_sum,map_smul,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,remaining,div_eq_mul_inv,one_mul]
  simp only [mul_comm]

theorem total_nonneg : 0 ≤ total (assigned f st j lag) (f last) j g lag A C := by
  rw [← cost]
  refine sum_nonneg fun r _ => mul_nonneg ?_ ?_
  · refine prod_nonneg fun a _ => ?_
    unfold assigned
    cases role f a with
    | some i => exact zero_le_one
    | none =>
      simp only [Option.elim]
      cases st a <;> simp only [statusChoice,Choice.single,Choice.center] <;> positivity
  have ok := Terms.assignedGood f st j lag r
  unfold Terms.price prefixBill
  refine add_nonneg (sum_nonneg fun d _ => div_nonneg
    (A.nonnegative _ (ok.retire (f last) j (j+1+lag) g)) (by positivity)) (div_nonneg ?_ (by positivity))
  unfold Terms.afterCost
  split
  · exact C.nonnegative _ (ok.extend _ _ _ _ _ _ (fun _ => zero_le_one) _)
  exact sum_nonneg fun i _ => mul_nonneg (by positivity)
    (C.nonnegative _ (ok.extend _ _ _ _ _ _ (Terms.portionNN _ _) _))

#print axioms total_nonneg
#print axioms tile_eq
end Contract
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
