import Uniform2752QuietReplace
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset PhysicalRanks
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
noncomputable section
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X]
theorem sum_slot (h : H) (c0 : Site) (Q : (H → Site) → ℚ) :
  ∑ e, Q e = ∑ e0 ∈ (univ : Finset (H → Site)).filter (fun e => e h = c0),
    ∑ s : Site, Q (Function.update e0 h s) := by
 rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (H → Site))) (t := (univ : Finset (H → Site)).filter
  (fun e => e h = c0)) (g := fun e => Function.update e h c0)
  (fun e _ => mem_filter.mpr ⟨mem_univ _, by simp⟩)]
 apply sum_congr rfl
 intro e0 he0
 have he : e0 h = c0 := (mem_filter.mp he0).2
 have hfib : (univ : Finset (H → Site)).filter (fun e => Function.update e h c0 = e0) =
   (univ : Finset Site).image (fun s => Function.update e0 h s) := by
  ext e
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro hu
    refine ⟨e h, ?_⟩
    funext j
    by_cases hj : j = h
    · subst hj; simp
    · have := congrFun hu j
      simp [Function.update_of_ne hj] at this ⊢
      exact this.symm
  · rintro ⟨s, rfl⟩
    funext j
    by_cases hj : j = h
    · subst hj; simp [he]
    · simp [Function.update_of_ne hj]
 rw [hfib, sum_image]
 intro s _ t _ hst
 have := congrFun hst h
 simpa using this
def hybW (p : X → Path) (S : H → Finset X) (M : H → ℚ) (c : Site) (a q : H → ℚ) (R : Finset H)
    (j : H) (s : Site) : ℚ :=
 if j ∈ R then M j * fill c (a j) (q j) s else (countSite p (S j) s : ℚ)
#print axioms sum_slot
end
end Short2755.Primary.RootGame.Alias29.Reentry
