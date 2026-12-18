import Alias29PinCluster
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paired
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000
variable {X : Type} {p : X → Path} {S T : Finset X} {M : ℚ} {d t u j lag : ℕ}
theorem groupRatio (width : u ≤ 2^j) (delay : lag ≤ j+d) (short : lag ≤ 11) :
    (ceiling (u*2^d):ℚ)/2^d ≤ 2^j/(2:ℚ)^lag := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have l : ceiling (u*2^d) ≤ ceiling (2^(j+d)) := by
    rw [pow_add]
    exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ width) _)
  have h := (Nat.mul_le_mul_right (2^lag) l).trans (ceilingPower delay short)
  rw [pow_add] at h
  exact_mod_cast h
theorem clusterPrice {key : X → Fin u} (old : Sparse p key S d M) (sub : T ⊆ S)
    (ht : d ≤ t) (he : t ≤ 44) (base : ℕ) {y : Site}
    (a : ∀ x ∈ T, ((p x).site d).val = (base+(key x).val)%2049)
    (b : ∀ x ∈ T, (p x).site t=y)
    (width : u ≤ 2^j) (delay : lag ≤ j+(t-d)) (short : lag ≤ 11) :
    Sparse p blank T t (M*(2^j/(2:ℚ)^lag)) := by
  apply sparseMono p (cluster old sub ht he base a b) (Subset.refl _)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (groupRatio width delay short) (sparseNonneg p old)
theorem perSite {key : X → Fin u}
    (price : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, key x=key y) → Sparse p blank T d M) :
    Sparse p key S d M := by
  intro T sub e
  exact price T sub (fun x hx y hy => (e x hx y hy).1) T (Subset.refl _)
    (fun x hx y hy => ⟨rfl,(e x hx y hy).2⟩)
#print axioms clusterPrice
#print axioms perSite
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
