import Uniform2754ChainRadiusProofLateSelected
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}
open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r
namespace LatePair
variable {p : Paired.Pick (Fin n)} {incoming first : Bool}
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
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

end

theorem forcedCap {l : Mask} {u : ℕ} {f : Fin 4 → Bool}
    {a : Paired.Labeling l (Fin n)} (y : Paired.Choices g u 7 f (Paired.role a))
    (S : Finset (Fin n)) :
    (sharedSet (Paired.picked y) S).card + l.card*2 ≤ n := by
  have disj : Disjoint (sharedSet (Paired.picked y) S) (univ.image a) := by
    rw [disjoint_left]
    intro j hj ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    have mem : Paired.picked y (a b) ∈ Paired.offers (g (a b)) u 7 f (Paired.role a (a b)) :=
      List.get_mem _ _
    rw [(mem_filter.mp hj).2,Paired.roleAt,Paired.offers] at mem
    split at mem
    · contradiction
    rw [Choice.reserved] at mem
    split at mem
    · simp at mem
    obtain ⟨x,_,hx⟩ := List.mem_map.mp mem
    split at hx
    · contradiction
    rename_i hne
    exact hne (Choice.plain.inj hx)
  have h := card_le_univ ((sharedSet (Paired.picked y) S) ∪ univ.image a)
  rw [card_union_of_disjoint disj,card_image_of_injective _ a.injective,card_univ,
    Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Fintype.card_fin] at h
  exact h

theorem forcedChecks (dom : Paired.History2754Arrival.domain 7 g) (h : 3 ≤ n) (k : n ≤ 5)
    (cap : ∀ m ∈ Paired.Duty.selected d incoming first,
      n ≤ (Partial.due incoming d m).card*2+1 ∨
      (n ≤ (Partial.due incoming d m).card*2+2 ∧ requestsAt m d ≠ [])) :
    RadiusChecks i d g p incoming first (fun _ _ _ => 0) := by
  intro m hm
  refine ⟨fun _ _ => le_rfl,?_⟩
  intro x l a y _ _
  have b (S : Finset (Fin n)) (t : Fin n → Status) :
      stats d g (Paired.picked y) t S .shared + l.card*2 ≤ n := by
    rw [shared_stat]
    exact forcedCap y _
  have muted : (mutedSet (Paired.picked y)).card ≤ 4 := by
    have t := muteCap y
    have e := forcedCap y univ
    omega
  let T1 := afterwards 7 g defer (Paired.picked y)
  have c := b (univ \ Cohorts.live T1) T1
  have z := cap m hm
  change n ≤ l.card*2+1 ∨ (n ≤ l.card*2+2 ∧ _) at z
  rcases z with e|⟨e,more⟩
  · exact (Sparse.totalEmpty (d:=d) (m:=m) (Event.width i) dom h (by omega) muted
      (Nat.le_of_add_le_add_right (le_trans c (by omega)))).le
  exact (spareTotal (Event.width i) dom h (by omega) muted more
    (Nat.le_of_add_le_add_right (le_trans c (by omega)))).le

theorem forcedThree {g3 : Fin 3 → Status} (p3 : Paired.Pick (Fin 3))
    (dom : Paired.History2754Arrival.domain 7 g3) (prior : incoming=true ∨ first=true) :
    RadiusChecks i d g3 p3 incoming first (fun _ _ _ => 0) := by
  apply forcedChecks dom (by decide) (by decide)
  intro m hm
  have duePos : (Partial.due incoming d m).Nonempty := by
    rcases prior with hi|hf
    · refine ⟨0,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      simpa using hi
    exact (mem_filter.mp hm).2.resolve_left (by simp [hf])
  left
  have := card_pos.mpr duePos
  omega

#print axioms forcedThree

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
