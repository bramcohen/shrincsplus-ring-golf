import Uniform2754OrderedContractTile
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

def Positive (R : Op) : Prop := ∀ T : Table, 0 ≤ T → 0 ≤ R T

theorem step_pos {r : Lane → ℚ} (h : ∀ l, 0 ≤ r l) : Positive (step r) := by
  intro T hT c
  exact sum_nonneg fun l _ => mul_nonneg (h l) (hT _)

theorem compose_pos (r : Fin n → Op) (h : ∀ i, Positive (r i)) : Positive (compose n r) := by
  induction n with
  | zero => exact fun _ hT => hT
  | succ n ih =>
    intro T hT
    rw [compose,Module.End.mul_apply]
    exact ih _ (fun i => h i.succ) _ (h 0 _ hT)

theorem select_pos (test : Bool → Prop) {fee : Lane → ℚ} (h : ∀ l, 0 ≤ fee l) :
    Positive (step (select test fee)) := by
  apply step_pos
  intro l
  unfold select
  split
  · exact h l
  exact le_rfl

theorem cost_pos (A : Book n s) : 0 ≤ costTable A :=
  fun c => mul_nonneg (Nat.cast_nonneg _) (rolledGood A.step s c)

variable {shape : List Tile} (last : Fin shape.length) (j lag g : ℕ)
    (A : Book n (j+1+lag)) (C : Book (n+1) (j+1+lag))

theorem pins_pos : Positive (compose shape.length (pins last j lag g)) := by
  apply compose_pos
  intro i
  unfold pins marked
  split <;> exact select_pos _ (Terms.markerNN _ _ _ _)

theorem carrier_pos (test : Bool → Prop) {fee : Lane → ℚ} (h : ∀ l, 0 ≤ fee l) :
    0 ≤ carrierTable last j lag g C test fee :=
  pins_pos last j lag (g+1) _ (select_pos test h _ (cost_pos C))

theorem final_pos : 0 ≤ finalTable last j lag g C := by
  unfold finalTable
  split
  · exact carrier_pos last j lag g C _ (fun _ => zero_le_one)
  exact sum_nonneg fun i _ => smul_nonneg (by positivity)
    (carrier_pos last j lag g C _ (Terms.portionNN _ _))

theorem tile_pos : 0 ≤ tileTable last j lag g A C := by
  unfold tileTable
  exact add_nonneg (sum_nonneg fun _ _ => smul_nonneg (by positivity)
    (pins_pos last j lag g _ (cost_pos A))) (smul_nonneg (by positivity)
      (final_pos last j lag g C))

#print axioms tile_pos
end Contract
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
