import Uniform2754OrderedFullTag
import Uniform2754ChainOrderedProofNativeGroup

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
open Finset Paired Paired.Forest.Single.Prefix.Mixed
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (atTime)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000

/-- Separate prepayment and full radius even when the remaining premium is one. -/
def familyCode (s : Status) :=
  Nat.pair (ageAt 8 s) (Nat.pair (fullRadius s) (Nat.pair (Paired.badge s) s.live.toNat))

theorem no_offer {k : Fin 3} {j m t : ℕ} {a : Offer} (h : a ∈ menuAt j)
    (age : ageAt 8 a.1 = 1) (cap : fullRadius a.1 ≤ budget t)
    (small : m < 5+(36-(j+1))-t) : (menuRate k j 36 m a).selected = 0 := by
  rcases mem_insert.mp h with rfl|h
  · simp [ageAt] at age
  rcases mem_insert.mp h with rfl|h
  · simp [ageAt] at age
  obtain ⟨⟨r,⟨rad,paid⟩,d⟩,hm,rfl⟩ := mem_image.mp h
  simp only [mem_filter,slots,mem_product,mem_range,mem_insert,mem_singleton,mem_univ,
    mem_Icc] at hm
  simp only [ageAt] at age
  simp only [fullRadius] at cap
  have r0 : (r-1)/4 = 7 := by omega
  have dt : min 2 (d-1) ≤ t := by unfold budget at cap;split_ifs at cap <;> omega
  have time : 4*((r-1)/4)+(r-1)%4+1=r := by omega
  have cut : ¬ cutoff 36 (36-(j+1)) r (d:ℤ) ≤ m := by
    simp only [cutoff, Ordered.premium,Int.natAbs_natCast]
    split_ifs <;> omega
  have nd : d ≠ 0 := by omega
  rw [show 36-(j+1)=35-j by omega] at cut
  simp [menuRate,atTime,time,form,nd,cut]

theorem zero_selection (k : Fin 3) {j m t : ℕ} {s : Status}
    (age : ageAt 8 s = 1) (cap : fullRadius s ≤ budget t)
    (small : m < 5+(36-(j+1))-t) :
    (ceilingRates k j 36 m familyCode (familyCode s)).selected = 0 := by
  apply le_antisymm _ (peakPos ..)
  unfold peak
  apply Finset.max'_le
  intro x hx
  rcases mem_insert.mp hx with rfl|h
  · exact le_rfl
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  obtain ⟨h,eq⟩ := mem_filter.mp ha
  obtain ⟨e,f⟩ := Nat.pair_eq_pair.mp eq
  have c : fullRadius a.1 ≤ budget t := (Nat.pair_eq_pair.mp f).1.trans_le cap
  rw [no_offer h (e.trans age) c small,zero_div]

theorem prior_selected_zero {n : ℕ} (k : Fin 3) {j m : ℕ}
    {g : Fin n → Status} {w : Window} (tag : FullTag 8 g w)
    (mark : Marks (Fin n)) (r : Fin n → Choice) (i : Fin n)
    (age : ageAt 8 (afterwards 8 g mark r i) = 1)
    (small : m < 5+(36-(j+1))-w.tx) :
    (ceilingRates k j 36 m familyCode (familyCode (afterwards 8 g mark r i))).selected = 0 := by
  apply zero_selection k age _ small
  simp only [afterwards,Status.after] at age ⊢
  split_ifs at age ⊢
  · exact tag i age
  · simp [ageAt] at age
  · simp [ageAt] at age

#print axioms prior_selected_zero
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
