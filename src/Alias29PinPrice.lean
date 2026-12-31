import Alias29ContactsPairTail
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paths Paired
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
variable {X K : Type} {p : X → Path} {S T : Finset X} {M : ℚ} {d t : ℕ}
theorem project {key : X → K} {B : Type} [DecidableEq B] (f : X → B) (F : Finset B)
    (old : Sparse p key S d M) (sub : T ⊆ S) (ht : d≤t) (he : t≤44)
    (h : ∀ x ∈ T, f x ∈ F)
    (agreement : ∀ x ∈ T, ∀ y ∈ T, f x=f y →
      key x=key y ∧ read (p x) d (t-d) = read (p y) d (t-d)) :
    Sparse p blank T t (F.card*M/2^(t-d)) := by
  intro U u e
  rw [le_div_iff₀ (by positivity),mul_assoc,← pow_add,show 44-t+(t-d)=44-d by omega]
  refine groupCount f U F (fun x hx => h x (u hx)) M _ ?_
  intro V v same
  apply old V (v.trans (u.trans sub))
  intro x hx y hy
  have a := agreement x (u (v hx)) y (u (v hy)) (same x hx y hy)
  refine ⟨a.1,?_⟩
  intro i lo hi
  by_cases pre : i < t
  · have q := congrFun a.2 (⟨i-d,by omega⟩ : Fin (t-d))
    simp only [read,show d+(i-d)=i by omega] at q
    exact q
  exact (e x (v hx) y (v hy)).2 i (by omega) hi
def siteRate (n : ℕ) := (ceiling (2^n):ℚ)/2^n
theorem pin (old : Sparse p blank S d M) (sub : T ⊆ S) (ht : d≤t) (he : t≤44)
    {x y : Site} (a : ∀ v ∈ T, (p v).site d=x) (b : ∀ v ∈ T, (p v).site t=y) :
    Sparse p blank T t (M * siteRate (t-d)) := by
  have h := project (fun v => read (p v) d (t-d)) (fiber x.val (t-d) y.val) old sub ht he
    (by
      intro v hv
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have e := position (p v) d (t-d)
      rw [Nat.add_sub_of_le ht,a v hv,b v hv] at e
      exact e.symm) (fun _ _ _ _ e => ⟨rfl,e⟩)
  apply sparseMono p h (Subset.refl _)
  rw [siteRate,←mul_div_assoc,mul_comm M]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (fiberCap ..))
    (sparseNonneg p old)) (by positivity)
theorem ownerPin {u : ℕ} {key : X → Fin u} {x y : Site}
    (old : Sparse p key S 0 M) (sub : T ⊆ S) (hx : x.val < u) (he : t≤44)
    (a : ∀ v ∈ T, (p v).site 0 ≠ x ∧ ((p v).site 0).val=(key v).val)
    (b : ∀ v ∈ T, (p v).site t=y) :
    Sparse p blank T t (M * ((ceiling (u*2^t) - 2^t/2049:ℕ):ℚ)/2^t) := by
  have h := project (fun v => (key v,read (p v) 0 t)) (firstFiber u t x.val y.val)
    old sub (Nat.zero_le _) he (by
      intro v hv
      obtain ⟨m,n⟩ := a v hv
      refine mem_filter.mpr ⟨mem_univ _,fun e => m (Fin.ext (n.trans e)),?_⟩
      have e := position (p v) 0 t
      rw [zero_add,n,b v hv] at e
      exact e.symm) (fun _ _ _ _ e => Prod.mk.inj e)
  apply sparseMono p h (Subset.refl _)
  rw [Nat.sub_zero,mul_comm M]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (firstCap hx y.isLt))
    (sparseNonneg p old)) (by positivity)
#print axioms pin
#print axioms ownerPin
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
-- probe orig032 1231
