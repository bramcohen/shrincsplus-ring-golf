import Uniform2754ChainRadiusProofJointNumber
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

namespace Joint
open Polynomial

abbrev Channel := Bool → ℕ → ℕ → ℚ

def lots (freq : Code → ℕ) (m t : ℕ) : Channel :=
  fun ordinary D k =>
    let a := lanePrice (coldGroups freq) 0 m (D-k)
    let b := lanePrice (hotGroups freq) 1 t k
    let c := lanePrice (quietGroups freq) 1 t k
    a * (if ordinary then c else b-c)

def term (ctx : Context) (q : ℕ) (p : EarlyTables) (u : LateTables)
    (D k : ℕ) :=
  ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,
  ∑ s ∈ range (ctx.extra+1),∑ r ∈ range (q+1),∑ j ∈ range (q+1),
    (p b r*u b s r).coeff ((q+1)*D+j) *
      (((D.factorial * ctx.extra.descFactorial s : ℕ):ℚ) *
        Signed.mix (sleepers (ctx.dark-(D+s)) (ctx.recent-k-s))
          (ChainRim.price ctx.active) j)

def dotCost (N : ℕ) (L tab : Channel) :=
  ∑ D ∈ range (N+1), ∑ k ∈ range (D+1),
    (L false D k*tab false D k + L true D k*tab true D k)

def atRank (t : ℕ) (W : ℕ → ℚ) (ctx : Context) (q : ℕ) (p : EarlyTables) (u : LateTables) :
    Channel :=
  fun ordinary D k =>
    W (if ordinary then t else t-1) * term ctx q p u D k / 2048^D

theorem dotPrice (freq : Code → ℕ) (m t : ℕ) (W : ℕ → ℚ)
    (ctx : Context) (q : ℕ) (p : EarlyTables) (u : LateTables) :
    billNumber freq m t W ctx q p u =
      dotCost ctx.common (lots freq m t) (atRank t W ctx q p u) := by
  unfold billNumber maskedCost dotCost
  simp_rw [sum_comm (s:=range (q+1)) (t:=range (ctx.common+1))]
  simp_rw [sum_comm (s:=range (ctx.extra+1)) (t:=range (ctx.common+1))]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  simp only [packedBlend,mul_sum]
  simp_rw [sum_comm (s:=range (q+1)) (t:=range (D+1))]
  simp_rw [sum_comm (s:=range (ctx.extra+1)) (t:=range (D+1))]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  simp only [atRank,term,mul_sum,Finset.sum_div,←sum_add_distrib,lots,
    Bool.false_eq_true,if_false,if_true]
  refine sum_congr rfl fun b _ => sum_congr rfl fun s _ =>
    sum_congr rfl fun r _ => sum_congr rfl fun j _ => ?_
  simp only [jointValue,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hk))]
  ring

theorem dotSum {U : Type} (I : Finset U) (N : ℕ) (L : Channel) (tab : U → Channel) :
    (∑ i ∈ I,dotCost N L (tab i)) =
      dotCost N L (fun a D k => ∑ i ∈ I,tab i a D k) := by
  simp only [dotCost,mul_sum,←sum_add_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

#print axioms dotPrice
end Joint

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
