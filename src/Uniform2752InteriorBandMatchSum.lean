import Uniform2752InteriorBandMatching

/-! Sum over the compatible configurations of each history,
then regroup by configuration. Only histories compatible with
the same configuration must have distinct label lists. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Assignment
open Finset Labels
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι ρ Λ Ω : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ] [Fintype Λ]
    {M : Model ι ρ} {I : Finset ρ} {b : ι → ℚ} (a : M.Assignment I b Λ)

def history (c : ρ → Conf ι) (l : Fin (a.order c).length → Λ) :=
  chain (a.order c).w (a.order c).length l

omit [Fintype ι] in
theorem history_nonneg (c : ρ → Conf ι) (hc : M.ok I c)
    (l : Fin (a.order c).length → Λ) : 0 ≤ a.history c l := by
  unfold history chain
  exact prod_nonneg fun i _ => (a.valid c hc).1 i.val i.isLt _ _

theorem regroup {H : ρ → ℚ} {P : ι → ℚ} (h : M.Hyp H P)
    (W : Finset Ω) (allowed : Ω → Finset (ρ → Conf ι))
    (ok : ∀ x ∈ W, ∀ c ∈ allowed x, M.ok I c)
    (code : ∀ c, Ω → Fin (a.order c).length → Λ)
    (inj : ∀ c, M.ok I c → Set.InjOn (code c) ↑(W.filter fun x => c ∈ allowed x)) :
    ∑ x ∈ W, ∑ c ∈ allowed x, M.excess I c * a.history c (code c x) ≤ a.amount := by
  let C := univ.filter (M.ok I)
  have eq (x : Ω) (hx : x ∈ W) : allowed x = C.filter fun c => c ∈ allowed x := by
    ext c
    exact ⟨fun hc => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ok x hx c hc⟩,hc⟩,
      fun hc => (mem_filter.mp hc).2⟩
  calc
    _ = ∑ x ∈ W, ∑ c ∈ C, if c ∈ allowed x then
          M.excess I c * a.history c (code c x) else 0 := by
      refine sum_congr rfl fun x hx => ?_
      rw [← sum_filter,← eq x hx]
    _ ≤ a.amount := by
      rw [sum_comm]
      refine sum_le_sum fun c hc => ?_
      have good := (mem_filter.mp hc).2
      rw [← sum_filter,← mul_sum]
      have nn : 0 ≤ M.excess I c := prod_nonneg fun t _ =>
        mul_nonneg (h.κ0 t _) (prod_nonneg fun _ _ => edge_nonneg h _ _)
      apply mul_le_mul_of_nonneg_left _ nn
      rw [← sum_image (inj c good)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun l _ _ => a.history_nonneg c good l)

#print axioms regroup
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Assignment
