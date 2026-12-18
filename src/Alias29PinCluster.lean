import Alias29PinProduct
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paired
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000
variable {X : Type} {p : X → Path} {S T : Finset X} {M : ℚ} {d t u : ℕ}
def index (base n : ℕ) (key : X → Fin u) (p : X → Path) (d : ℕ) (x : X) :=
  base*2^n+((key x).val*2^n+encode n (read (p x) d n))
theorem cluster {key : X → Fin u} (old : Sparse p key S d M) (sub : T ⊆ S) (ht : d ≤ t)
    (he : t ≤ 44) (base : ℕ) {y : Site}
    (a : ∀ x ∈ T, ((p x).site d).val = (base+(key x).val)%2049)
    (b : ∀ x ∈ T, (p x).site t=y) :
    Sparse p blank T t (M*(ceiling (u*2^(t-d)):ℚ)/2^(t-d)) := by
  let n := t-d
  have h := project (index base n key p d) (band (base*2^n) (u*2^n) y.val) old sub ht he
    (by
      intro x hx
      have m := position (p x) d n
      rw [show d+n=t by omega,a x hx,b x hx] at m
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_right _ _,Nat.add_lt_add_left
        (flatten_lt (key x).isLt (read (p x) d n)) _⟩,?_⟩
      unfold index
      rw [←Nat.add_assoc,←Nat.add_mul,m]
      rw [Nat.add_mod,Nat.add_mod ((base+(key x).val)%2049*2^n),Nat.mod_mul_mod])
    (by
      intro x _ z _ e
      have h := Nat.add_left_cancel (show base*2^n+_=base*2^n+_ from e)
      change (key x).val*2^n+encode n (read (p x) d n)=(key z).val*2^n+encode n (read (p z) d n) at h
      rcases lt_trichotomy (key x).val (key z).val with l|l|l
      · have := flatten_lt l (read (p x) d n);omega
      · rw [l] at h
        exact ⟨Fin.ext l,faithful _ (Nat.add_left_cancel h)⟩
      have := flatten_lt l (read (p z) d n);omega)
  apply sparseMono p h (Subset.refl _)
  rw [mul_comm M]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bandMax ..))
    (sparseNonneg p old)) (by positivity)
#print axioms cluster
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
