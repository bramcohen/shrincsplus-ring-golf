import Uniform2754ChainRepairGapHalfMarker

/-! Replace the signed endpoint constraints by an initial interval of row indices. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Half
open Cover Finset
variable {β : Type} [AddCommMonoid β]
noncomputable section

def width (g b : ℕ) := min b (2 * radius b + g)

def first (g b : ℕ) := b - width g b

def filled (g b : ℕ) (x : ℤ) := min b (x - g).toNat - first g b

theorem filled_le (g b : ℕ) (x : ℤ) : filled g b x ≤ width g b := by
  unfold filled first
  omega

theorem filled_all (g b : ℕ) : filled g b (b+(g:ℤ)) = width g b := by
  unfold filled first width
  omega

theorem incoming_iff (rev : Bool) (stop x : ℤ) (g b : ℕ)
    (p : 0 < b) (u : b < 2048) (r : ℤ) :
    r ∈ Band.incoming ((grid rev).side stop) g x b (marker rev b) ↔
      (first g b : ℤ) ≤ r ∧ r < b ∧ r + g < x := by
  have h := marker_left ⟨b,u⟩ rev p
  rw [Band.incoming,mem_filter,mem_Ico]
  change (0 ≤ r ∧ r < b) ∧ (grid rev).left (marker rev b) ≤ r + g ∧ r + g < x ↔ _
  rw [h]
  unfold first width
  dsimp
  omega

theorem incoming_sum (rev : Bool) (stop x : ℤ) (g b : ℕ)
    (p : 0 < b) (u : b < 2048) (v : ℤ → β) :
    (∑ r ∈ Band.incoming ((grid rev).side stop) g x b (marker rev b), v r) =
    ∑ k ∈ range (filled g b x), v ↑(first g b + k) := by
  symm
  refine sum_bij (fun k _ => ((first g b + k : ℕ) : ℤ)) ?_ ?_ ?_ (by intros; rfl)
  · intro k hk
    rw [incoming_iff rev stop x g b p u]
    rw [mem_range,filled] at hk
    omega
  · intros
    omega
  · intro r hr
    rw [incoming_iff rev stop x g b p u] at hr
    refine ⟨r.toNat - first g b, ?_, by omega⟩
    rw [mem_range,filled]
    omega

theorem prev_index (g b i : ℕ) (h : width g b < b) :
    first g b + i + g - (b - 2*radius b) = i := by
  unfold first
  unfold width at *
  omega

#print axioms incoming_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Half
