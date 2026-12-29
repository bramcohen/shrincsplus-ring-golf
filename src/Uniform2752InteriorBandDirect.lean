import Uniform2752InteriorBandPayment

/-! The all-direct case, including a complete triple, needs no
bounds for interior selections. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
  {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ} {I : Finset ρ}

variable {a d : ι → ℚ} {m K D W : Finset ι} {g : ι → Option ι}

variable {w : Finset ι → ℚ} {u : ι → ℚ} {fee : ℚ}

theorem injections_empty (W : Finset ι) :
    injections ∅ W = if W = ∅ then {fun _ => none} else ∅ := by
  have vanish (f : ι → Option ι) (hf : Fixed ∅ W f) : f = fun _ => none := by
    funext y
    cases e : f y with
    | none => rfl
    | some x => exact (notMem_empty _ (hf.2.1 y x e)).elim
  ext f
  simp only [injections,mem_filter,mem_univ,true_and]
  split
  · rename_i eq
    subst W
    rw [mem_singleton]
    refine ⟨vanish f,fun e => ?_⟩
    subst f
    simp [Fixed]
  rename_i ne
  simp only [notMem_empty,iff_false]
  intro hf
  obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr ne
  exact (hf.1 y).mpr hy (congrFun (vanish f hf) y)

theorem direct_payment (h : M.Hyp H P) (c : ρ → Conf ι) (r : ℚ)
    (a1 : ∀ x, 1 ≤ a x) (d0 : ∀ y, 0 ≤ d y)
    (cap : ∀ m ∈ M.Mon v, ∀ y ∈ K, ∑ x ∈ m, M.reduced a y (some x) ≤ d y / M.B)
    (pay : ∑ m ∈ M.Mon v, M.baseCost v r m * (∏ x ∈ m, a x) ≤ fee) :
    ∑ cv ∈ univ.filter (M.compat v I c) with heads (M.nonheads I c) cv = K,
      M.κ v cv.1 * falling r M.B cv.1.card * ∏ y ∈ K, M.edge (cv.2 y) y ≤
      fee * ∏ y ∈ K, d y / M.B := by
  have pm : ∀ W ⊆ K, ∑ m ∈ M.Mon v,
      M.baseCost v r m * (∏ x ∈ m, a x) * M.residual a (m \ univ) W ≤
      fee * ∏ _y ∈ W, (0 : ℚ) / M.B := by
    intro W _
    have cut (m : Finset ι) : m \ univ = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_univ _)
    simp_rw [cut]
    by_cases e : W = ∅
    · simpa [residual,injections_empty,e] using pay
    simp [residual,injections_empty,e]
  simpa using first_payment (I := I) (u := fun _ => 0) h c r a1 d0
    (D := univ) (K := K) (by simpa using cap) pm

#print axioms direct_payment
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
