import Uniform2754IncompleteRateLayers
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

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem

theorem hitIff (y : ℤ) (u : Spot) (i : ℕ) (x : ℤ) (age : u.1 < 11) :
    canFollow y u.2 u.1 (i,x) ↔ (x-intervalStart y u i) % 2049 < size (11+i-u.1) := by
  have e := intervalResidue y u i x age
  unfold Geometry.same at e
  change Geometry.reaches (1024+u.2) (11+i-u.1) (size i*y+(1024+x)) ↔ _
  constructor
  · rintro ⟨w,hw,lt,hit⟩
    unfold Geometry.same at hit
    omega
  intro lt
  refine ⟨(x-intervalStart y u i) % 2049,by omega,lt,?_⟩
  unfold Geometry.same
  omega

def countHits (width start span : ℤ) : ℕ :=
  if 2049 ≤ span then width.toNat else
    (min (width - start%2049) span).toNat + (min width (start%2049 + span - 2049)).toNat

theorem countHits_eq (width start span : ℤ) (small : width ≤ 2049) (pos : 0 ≤ span) :
    ((Ico 0 width).filter (fun x => (x-start)%2049 < span)).card =
      countHits width start span := by
  rw [countHits]
  split
  · rename_i big
    have e : (Ico 0 width).filter (fun x => (x-start)%2049 < span) = Ico 0 width := by
      ext x
      simp only [mem_filter,mem_Ico]
      omega
    rw [e,Int.card_Ico,sub_zero]
  · rename_i lt
    let a := start%2049
    have e : (Ico 0 width).filter (fun x => (x-start)%2049 < span) =
        Ico a (min width (a+span)) ∪ Ico 0 (min width (a+span-2049)) := by
      ext x
      simp only [mem_filter,mem_Ico,mem_union,a]
      omega
    rw [e,card_union_of_disjoint,Int.card_Ico,Int.card_Ico]
    · unfold a
      omega
    apply disjoint_left.mpr
    simp only [mem_Ico,a]
    intro x
    omega

theorem layerCount (L y : ℤ) (u : Spot) (i : ℕ) (age : u.1 < 11)
    (small : L*size i + 1 ≤ 2049) :
    (layerHits L y u i).card =
      countHits (L*size i + 1) (intervalStart y u i) (size (11+i-u.1)) := by
  rw [←countHits_eq _ _ _ small (by unfold size; positivity)]
  congr 1
  ext x
  simp only [layerHits,mem_filter,mem_Icc,mem_Ico,hitIff _ _ _ _ age]
  omega

#print axioms layerCount
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
