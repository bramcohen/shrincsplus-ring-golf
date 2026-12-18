import Uniform2754SmallDueDark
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
variable {z : Fin n → Run}
local notation "T" => afterwards 7 g defer r
def sharedSet (r : Fin n → Choice) (L : Finset (Fin n)) :=
  L.filter fun j => r j = .plain .dark

theorem shared_eq (r : Fin n → Choice) (z : Fin n → Run) :
    Assignment.common r z = sharedSet r (eligibleLate z) := by
  ext j
  simp [Assignment.common,openOwners,sharedSet,eligibleLate,and_comm]

def blockList (d : Fin 4) (g t : Fin n → Status) (C : Finset (Fin n)) :=
  classes (fun j : ↥C => (unitsAt d (g j.val):ℚ)/2048)
    (fun j => ageAt (t j.val)) univ keys

theorem block_eq (h : Clear g r z) (d : Fin 4) :
    (exactPrices h d).cs = blockList d g T (Assignment.common r z) := by
  have f : (fun j => aged g r z (pool h j)) =
      (fun j : ↥(Assignment.common r z) => ageAt (T j.val)) := by
    funext j
    have mem : j.val ∈ eligibleLate z :=
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp j.property).2.2⟩
    rw [ageAt_eq,←dark_eq (g:=g) (r:=r) mem]
    rfl
  unfold exactPrices
  dsimp only
  rw [f]
  rfl

theorem on_eq (z : Fin n → Run) :
    live8 z = n - (eligibleLate z).card := by
  have e : univ.filter (fun j => z j ≠ .dark) = (eligibleLate z)ᶜ := by
    ext j
    simp [eligibleLate]
  rw [live8,e,card_compl,Fintype.card_fin]

theorem lives_eq (g : Fin n → Status) (r : Fin n → Choice) (z : Fin n → Run) :
    Fintype.card {j : Fin n // BatchData.active g r z j} =
      (Cohorts.live (Cohorts.moved 8 (afterwards 7 g defer r) z)).card := by
  rw [Fintype.card_subtype]
  congr 1
  ext j
  simp only [mem_filter,Cohorts.live,BatchData.active,Wide.plainAfter,Cohorts.moved,
    afterwards,Function.comp_apply,Status.after]
  split_ifs <;> rfl
#print axioms block_eq
