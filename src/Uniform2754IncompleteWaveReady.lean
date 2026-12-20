import Uniform2754IncompleteWaveDraw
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
open _root_.Uniform2754.IncompleteSlots.Policy (Stock)

/-- Each available class supplies distinct labels. After choosing any
subset, the remaining classes still support the continuation. -/
def Ready (fit : Fits n) (i : ℕ) (inner : Bool) :
    Stock → ℕ → Finset (Fin n) → (Finset (Fin n) → ℚ≥0) → Prop
  | [], _, _, k => 1 ≤ k ∅
  | (w,a)::s, d, A, k =>
    ∃ V ⊆ A, V.card = a ∧ ∀ X ⊆ V, fit (.band i inner d w X.card) X ∧
      Ready fit i inner s (d+1) (A \ X) (fun Y => k (X ∪ Y))

variable {fit : Fits n} {i d : ℕ} {inner : Bool} {A : Finset (Fin n)}
  {k : Finset (Fin n) → ℚ≥0} {s : Stock}

theorem Ready.skip (h : Ready fit i inner s d A k) : 1 ≤ k ∅ := by
  induction s generalizing d A k with
  | nil => exact h
  | cons z s ih =>
    obtain ⟨w,a⟩ := z
    obtain ⟨V,_,_,tail⟩ := h
    simpa using ih (tail ∅ (empty_subset V)).2

theorem Ready.spreadLe (h : Ready fit i inner s d A k) (v : ℕ) :
    (s.map fun x => portion x.1 v * x.2).sum ≤
      (spread i inner v (s.map Prod.fst) d).draw fit A k := by
  induction s generalizing d A k with
  | nil => simp [spread,Scheme.draw]
  | cons z s ih =>
    obtain ⟨w,a⟩ := z
    obtain ⟨V,sub,size,tail⟩ := h
    simp only [List.map_cons,List.sum_cons,spread,Scheme.draw]
    apply add_le_add
    · apply mul_le_mul' le_rfl
      have one : (a : ℚ≥0) = ∑ _ ∈ V.powersetCard 1, (1 : ℚ≥0) := by
        simp [size]
      rw [one]
      have inc : V.powersetCard 1 ⊆ A.powerset := fun X m =>
        mem_powerset.mpr ((mem_powersetCard.mp m).1.trans sub)
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg inc fun _ _ _ => zero_le)
      apply sum_le_sum
      intro X hx
      obtain ⟨xs,xc⟩ := mem_powersetCard.mp hx
      obtain ⟨ok,next⟩ := tail X xs
      rw [xc] at ok
      rw [if_pos ok]
      simpa using next.skip
    simpa using ih (tail ∅ (empty_subset V)).2

#print axioms Ready.spreadLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
