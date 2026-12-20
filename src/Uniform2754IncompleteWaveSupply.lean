import Uniform2754IncompleteWaveBuckets
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteSlots (Weight)

theorem supply (v : Fin n → ℕ) (A : Finset (Fin n)) (w : ℕ → Weight) (d m : ℕ)
    (fit : Fits n) (i : ℕ) (inner : Bool) (B : Finset (Fin n)) (k : Finset (Fin n) → ℚ≥0)
    (avail : ∀ a ∈ A, d ≤ v a → a ∈ B)
    (test : ∀ j, d ≤ j → j < d+m → ∀ X ⊆ poolAt v A j, fit (.band i inner j (w j) X.card) X)
    (next : ∀ X ⊆ A, (∀ a ∈ X, d ≤ v a ∧ v a < d+m) → 1 ≤ k X) :
    Ready fit i inner (buckets v A w d m) d B k := by
  induction m generalizing d B k with
  | zero => exact next ∅ (empty_subset _) (by simp)
  | succ m ih =>
    rw [buckets,Ready]
    have sub : poolAt v A d ⊆ B := by
      intro a ha
      obtain ⟨inc,eq⟩ := mem_filter.mp ha
      exact avail a inc eq.ge
    refine ⟨_,sub,rfl,?_⟩
    intro X hx
    refine ⟨test d le_rfl (by omega) X hx,?_⟩
    apply ih
    · intro a ha le
      refine mem_sdiff.mpr ⟨avail a ha (by omega),?_⟩
      intro mem
      have e := (mem_filter.mp (hx mem)).2
      omega
    · exact fun j lo up => test j (by omega) (by omega)
    intro Y hy ok
    refine next _ (union_subset (hx.trans (filter_subset _ _)) hy) ?_
    intro a ha
    rcases mem_union.mp ha with mem | mem
    · have e := (mem_filter.mp (hx mem)).2
      omega
    have b := ok a mem
    omega

#print axioms supply
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
