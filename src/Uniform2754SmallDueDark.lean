import Uniform2754SmallDueCells
import Uniform2754ChainRimAges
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

def ageAt (s : Status) := match s with
  | .released 6 _ _ _ => 1
  | _ => if endUnits s = 8 then 1 else (0:ℕ)

def lateSet (t : Fin n → Status) (S : Finset (Fin n)) :=
  univ \ (Cohorts.live t ∪ S)

theorem support_eq {u : ℕ} {t : Fin n → Status} (hz : z ∈ Wide.available u 8 t) :
    eligibleLate z = lateSet t (entered t z) := by
  ext j
  by_cases h : (t j).live = true
  · have a := activeLive hz (j:=j) (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [eligibleLate,lateSet,Cohorts.live,h,a]
  have f : (t j).live = false := by simpa using h
  simp [eligibleLate,lateSet,Cohorts.live,entered,f]

theorem ageAt_eq (j : darkLabels g r z) :
    aged g r z j = ageAt (status g r z j.val) := by
  unfold aged high ageAt
  split <;> split <;> first | rfl | grind

theorem dark_eq {j : Fin n} (h : j ∈ eligibleLate z) :
    status g r z j = T j := by
  have hz : z j = .dark := (mem_filter.mp h).2
  simp only [status,Wide.plainAfter,hz,Status.after,Choice.shape,if_true]

theorem ageOutsideLate (j : darkLabels g r z) (off : j.val ∉ eligibleLate z) :
    aged g r z j = 1 := by
  have ne : z j.val ≠ .dark := fun e => off (mem_filter.mpr ⟨mem_univ _,e⟩)
  have nl : (status g r z j.val).live ≠ true := j.property
  rw [ageAt_eq]
  simp only [status,Wide.plainAfter,Status.after] at nl ⊢
  rw [if_neg (show (Choice.plain (z j.val)).shape ≠ .dark from ne)] at nl ⊢
  by_cases e : ((Choice.plain (z j.val)).shape.atSlot 3).live = true
  · rw [if_pos e] at nl
    exact (nl rfl).elim
  rw [if_neg e]
  change (if (if 4*8+((z j.val).finalBit-1)+1+11 ≤ 36 then (1:ℕ) else 8) = 8 then (1:ℕ) else 0) = 1
  rw [if_neg (show ¬4*8+((z j.val).finalBit-1)+1+11 ≤ 36 by omega),if_pos rfl]

def lateEmb (h : Clear g r z) : ↥(eligibleLate z) ↪ darkLabels g r z :=
  ⟨fun j => ⟨j.val,h j.val j.property⟩,fun _ _ e => Subtype.ext (congrArg (fun j : darkLabels g r z => j.val) e)⟩

theorem ageSum (h : Clear g r z) :
    (∑ j, aged g r z j) =
      Fintype.card (darkLabels g r z) - (eligibleLate z).card +
       ∑ j : ↥(eligibleLate z), ageAt (T j.val) := by
  let S := univ.image (lateEmb h)
  have eq := sum_add_sum_compl S (aged g r z)
  have ey : (∑ j ∈ Sᶜ,aged g r z j) = Sᶜ.card := by
    refine (sum_congr rfl (g:=fun _ => (1:ℕ)) ?_).trans (by simp)
    intro j hj
    apply ageOutsideLate
    intro mem
    exact (mem_compl.mp hj) (mem_image.mpr ⟨⟨_,mem⟩,mem_univ _,Subtype.ext rfl⟩)
  rw [←eq,ey,add_comm,card_compl]
  unfold S
  rw [sum_image (lateEmb h).injective.injOn,card_image_of_injective _ (lateEmb h).injective,card_univ,Fintype.card_coe]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [ageAt_eq,←dark_eq (g:=g) (r:=r) j.property]
  rfl

#print axioms ageSum
