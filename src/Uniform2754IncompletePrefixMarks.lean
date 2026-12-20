import Uniform2754IncompletePrefixSchedule
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits OrbitLimits.Suffix

def spotMarks (R : Roots) (s : Finset Spot) (r : ℕ) : ℚ :=
  ∑ u ∈ (univ : Finset ↥s).powerset.filter (fun u => u.card = r),
    ∏ z ∈ u, labelPrice R r z.val.1

theorem markSchedule {s : Finset Spot} (R : Roots) (a : ↥s ↪ Fin q) {r : ℕ}
    (zero : 0 < r → labelPrice R r 0 = 0) :
    marksAt R (OrbitLimits.Suffix.schedule a) r = spotMarks R s r := by
  let V := (univ.map a).powerset.filter (fun u => u.card = r)
  have sub : V ⊆ univ.filter (fun u : Finset (Fin q) => u.card = r) :=
    fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  unfold marksAt
  rw [←sum_subset sub]
  · have eq : (univ.map a).powerset = univ.powerset.image (fun u : Finset ↥s => u.map a) := by
      symm
      apply eq_of_subset_of_card_le
      · intro u hu
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
        exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hv))
      rw [card_image_of_injective _ (Finset.map_injective a),card_powerset,card_powerset,card_map]
    unfold V spotMarks
    rw [eq,filter_image,sum_image (Finset.map_injective a).injOn]
    simp only [card_map]
    apply sum_congr rfl
    intro u hu
    rw [markWeight,card_map,(mem_filter.mp hu).2,prod_map]
    apply prod_congr rfl
    intro z _
    have hit := (scheduleIff a (a z) z.val).mpr ⟨z,rfl,rfl⟩
    simp only [OrbitLimits.Suffix.stamp,hit]
  intro u hu no
  have card := (mem_filter.mp hu).2
  have outside : ¬u ⊆ univ.map a :=
    fun h => no (mem_filter.mpr ⟨mem_powerset.mpr h,card⟩)
  obtain ⟨j,hj,miss⟩ := not_subset.mp outside
  have none : OrbitLimits.Suffix.schedule a j = none := by
    cases h : OrbitLimits.Suffix.schedule a j with
    | none => rfl
    | some z =>
      obtain ⟨w,e,_⟩ := (scheduleIff a j z).mp h
      exact (miss (mem_map.mpr ⟨w,mem_univ _,e⟩)).elim
  unfold markWeight
  apply prod_eq_zero hj
  rw [card]
  simpa only [OrbitLimits.Suffix.stamp,none] using zero (card ▸ card_pos.mpr ⟨j,hj⟩)

#print axioms markSchedule
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
