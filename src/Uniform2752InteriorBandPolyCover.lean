import Uniform2752InteriorBandPaidSplit
import Uniform2752InteriorBandResolve

/-! Pointwise coverage by the actual polynomial, assuming the
resolution length check and the coefficient assigned to each key. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words
open Finset Uniform2752InteriorBandTariff
open scoped Classical
set_option autoImplicit false

def raw (K : Consts) (q left : ℕ) := Uniform2752InteriorBandTariff.split K q 3 [] [] left 128

def complete (K : Consts) (q left : ℕ) : Bool :=
  (polynomial K q left).length == (raw K q left).length

theorem polynomial_cover {X : Type} (w : X → ℕ) (K : Consts) (q left : ℕ)
    (c : Finset X → ℚ) (U : Finset X)
    (hu : 0 < K.weight) (c0 : ∀ m ⊆ U, 0 ≤ c m)
    (pool : ∀ x ∈ U, w x ∈ [1,2,4,8,16,32] ∨ w x = 64 ∨ w x = 128)
    (fits : ∀ b, (U.filter fun y => w y = b).card ≤ W b)
    (enough : left ≤ ∑ x ∈ U, w x)
    (check : complete K q left = true)
    (pay : ∀ m ⊆ U, m.card ≤ 4 → ∀ J v, represents w m J →
      (J,v) ∈ polynomial K q left → (v : ℚ) / K.weight ≤ c m) :
    1 ≤ ∑ m ∈ U.powerset, c m := by
  have perm : (polynomial K q left).Perm (raw K q left) :=
    Loop.resolve_perm _ (beq_iff_eq.mp check)
  refine paid_split w K q c U hu c0 pool fits 2 128 (by unfold levels; simp)
    ∅ U (by simp) (by simp) [] (by simp [represents]) rfl (by simp)
    left (Or.inl enough) ?_ ?_
  · intro x hx
    have p := pool x hx
    simp at p
    omega
  intro m sub size J v rep emit
  exact pay m sub size J v rep (perm.mem_iff.mpr (emit []))

#print axioms polynomial_cover
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words
