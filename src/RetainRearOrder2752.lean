import RetainRearBands2752
import RetainRearFields2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.RearGeometry2752
open RetainRearFields2752 (levels entry)
open Wide.History2754 (catalogue)
open Wide.History2754.Draws (heights)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem credit_band (J j : ℕ) (hu : J ≤ 8) (hj : j < J) :
    RetainRearFields2752.credit J j = band J j := by
  have h (k : ℕ) (hk : k ≤ 8) : 2^(9-k) = key k + 2 := by
    have a := half_step hk
    have b := half_pos (k+1)
    have c : half k = ((2^(9-k) : ℕ) : ℤ) := by
      simp [half,_root_.Short2755.Primary.RootGame.Alias29.Geometry.size]
    unfold key
    omega
  rw [RetainRearFields2752.credit, h J hu, h j (hj.le.trans hu), band]
  omega

theorem levels_map (q w d J : ℕ) (hu : J ≤ 8) :
    (levels q w d J).map WarmDemand2752.Level.v = (List.range J).map (band J) := by
  rw [levels,List.map_map]
  apply List.map_congr_left
  intro j hj
  exact credit_band J j hu (List.mem_range.mp hj)

private theorem ordered (J : ℕ) (hu : J ≤ 8) (l : List ℕ)
    (lt : l.Pairwise (· < ·)) (small : ∀ i ∈ l, i < J) :
    (l.map (band J)).Pairwise (· > ·) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨le,ord⟩ := List.pairwise_cons.mp lt
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨?_,ih ord (fun i hi => small i (List.mem_cons_of_mem _ hi))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have h := small j (List.mem_cons_of_mem _ hj)
    have := key_anti h hu
    have := key_anti (le j hj) (h.le.trans hu)
    unfold band
    omega

theorem levels_order (q w d J : ℕ) (hu : J ≤ 8) :
    ((levels q w d J).map WarmDemand2752.Level.v).Pairwise (· > ·) := by
  rw [levels_map q w d J hu]
  exact ordered J hu _ List.pairwise_lt_range (fun _ h => List.mem_range.mp h)

theorem levels_mem (q w : ℕ) (d : Fin 4) (J : ℕ) (hu : J ≤ 8) (v : ℕ) :
    v ∈ (levels q w d.val J).map WarmDemand2752.Level.v ↔
      v ∈ heights J (catalogue d J) ∧ 0 < v := by
  rw [levels_map q w _ J hu, band_mem J hu, List.mem_map]
  exact ⟨fun ⟨j,h,e⟩ => ⟨j,List.mem_range.mp h,e.symm⟩,fun ⟨j,h,e⟩ => ⟨j,List.mem_range.mpr h,e.symm⟩⟩

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.RearGeometry2752
