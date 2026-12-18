import Uniform2754ChainRadiusProofLateSelected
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

variable {p : Paired.Pick (Fin n)} {incoming first : Bool}
def freeLabels (g : Fin n → Status) (p : Paired.Pick (Fin n)) :=
  univ.filter fun i => p i = none ∧ (g i).live ≠ true

theorem freeCap {l : Mask} {u : ℕ} {f : Fin 4 → Bool}
    {a : Paired.Labeling l (Fin n)} (y : Paired.Choices g u 7 f (Paired.role a))
    (hp : p = pickBand g (Paired.picked y)) (S : Finset (Fin n)) :
    (sharedSet (Paired.picked y) S).card ≤ (freeLabels g p).card := by
  apply card_le_card
  intro j hj
  have off := (mem_filter.mp hj).2
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · simp [hp,pickBand,Paired.band,off,Choice.shape]
  intro on
  have mem : Paired.picked y j ∈ Paired.offers (g j) u 7 f (Paired.role a j) :=
    List.get_mem _ _
  rw [off] at mem
  cases e : Paired.role a j <;> simp [e,Paired.offers,Paired.menu,on,rootRuns] at mem

theorem muteCap {l : Mask} {u : ℕ} {f : Fin 4 → Bool}
    {a : Paired.Labeling l (Fin n)} (y : Paired.Choices g u 7 f (Paired.role a)) :
    (mutedSet (Paired.picked y)).card ≤ l.card*2 := by
  have sub : mutedSet (Paired.picked y) ⊆ univ.image a := by
    intro j hj
    by_contra ne
    have no : ¬∃ b,a b = j := fun ⟨b,hb⟩ => ne (mem_image.mpr ⟨b,mem_univ _,hb⟩)
    have eq : Paired.role a j = none := by simp [Paired.role,no]
    have mem : Paired.picked y j ∈ Paired.offers (g j) u 7 f (Paired.role a j) :=
      List.get_mem _ _
    rw [eq,Paired.offers] at mem
    obtain ⟨z,_,hz⟩ := List.mem_map.mp mem
    have h := (mem_filter.mp hj).2
    rw [←hz] at h
    exact h rfl
  refine le_trans (card_le_card sub) (le_trans card_image_le ?_)
  simp

theorem vacantChecks (dom : Paired.History2754Arrival.domain 7 g) (h : 3 ≤ n) (k : n ≤ 10)
    (cap : ∀ m ∈ Paired.Duty.selected d incoming first,
      (n ≤ 4 ∨ (Partial.due incoming d m).card ≤ 2) ∧
      ((freeLabels g p).card ≤ 1 ∨ ((freeLabels g p).card ≤ 2 ∧ requestsAt m d ≠ []))) :
    RadiusChecks i d g p incoming first (fun _ _ _ => 0) := by
  intro m hm
  refine ⟨fun _ _ => le_rfl,?_⟩
  intro x l a y eq _
  have muted : (mutedSet (Paired.picked y)).card ≤ 4 := by
    rcases (cap m hm).1 with low|low
    · exact le_trans (by simpa using card_le_univ (mutedSet (Paired.picked y))) low
    have t := muteCap y
    change l.card ≤ 2 at low
    omega
  have b (S : Finset (Fin n)) (t : Fin n → Status) : stats d g (Paired.picked y) t S .shared ≤
      (freeLabels g p).card := by rw [shared_stat];exact freeCap y eq _
  rcases (cap m hm).2 with low|⟨low,more⟩
  · exact (Sparse.totalEmpty (d:=d) (m:=m) (Event.width i) dom h k muted
      (le_trans (b _ _) low)).le
  exact (spareTotal (Event.width i) dom h k muted more (le_trans (b _ _) low)).le

#print axioms vacantChecks

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
