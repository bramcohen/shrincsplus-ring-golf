import Uniform2754HighSourceOrderedEventOrdPinRunDay

/-! Identify forced completion with the product of run sums in the
window. Outside the window the only allowed slice is empty. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.RunCover
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {α : Type} [DecidableEq α]
open RunChain Route
variable (R : ℕ → Slice) (b : ℕ → ℚ) (r : Pin → ℝ)

theorem bindings (U : Finset Pin) {t : ℕ} (ht : t ∈ Icc 10 45) :
    allowed R 36 U t = options ((R t)ᶜ) sh (slice U t) := by
  rw [mem_Icc] at ht
  have hh : ¬(t ≤ 9 ∨ 10+36 ≤ t) := by omega
  ext S
  simp only [allowed,mem_filter,mem_univ,true_and,hh,false_implies,options,mem_powerset]
  constructor
  · rintro ⟨hu,hp⟩
    refine ⟨fun i hi => mem_compl.mpr (hp i hi).1,fun i hi => hu i (mem_slice.mp hi),?_⟩
    intro i hi
    rcases (hp i hi).2 with h | ⟨y,hy,e⟩
    · exact Or.inl h
    · exact Or.inr ⟨y,hy,e⟩
  · rintro ⟨hs,hu,hp⟩
    refine ⟨fun i hi => hu (mem_slice.mpr hi),fun i hi => ⟨mem_compl.mp (hs hi),?_⟩⟩
    rcases hp i hi with h | ⟨y,hy,e⟩
    · exact Or.inl h
    · exact Or.inr ⟨y,hy,e⟩

theorem day_eq (U : Finset Pin) {t : ℕ} (ht : t ∈ Icc 10 45) :
    (∑ S ∈ allowed R 36 U t, dayWeight b r U t S) = day R b r U t := by
  rw [bindings R U ht]
  refine sum_congr rfl fun S _ => prod_congr rfl fun i _ => ?_
  by_cases hi : sh i ∈ S <;> simp [hi,mem_slice]

theorem forced_total {U : Finset Pin} (hu : ∀ p ∈ U, p.1 ∈ Icc 10 45) {N : ℕ} (hn : 45 ≤ N) :
    Route.forced R b r N 36 U = total R b r (Icc 10 45) U := by
  let f := fun t => ∑ S ∈ allowed R 36 U t, dayWeight b r U t S
  change (∏ i : Fin (N+1), f i.val) = _
  rw [Fin.prod_univ_eq_prod_range f]
  have sub : Icc 10 45 ⊆ range (N+1) := by
    intro t ht
    rw [mem_Icc] at ht
    exact mem_range.mpr (by omega)
  rw [← prod_subset sub (f := f) (by
    intro t _ ht
    have hd : t ≤ 9 ∨ 10+36 ≤ t := by rw [mem_Icc] at ht; omega
    have hm (i : Site) : (t,i) ∉ U := fun e => ht (hu _ e)
    have h : allowed R 36 U t = {∅} := by
      ext S
      simp [allowed,hd,hm]
      rintro rfl
      simp
    simp [f,h,dayWeight])]
  exact prod_congr rfl fun t ht => day_eq R b r U ht

#print axioms forced_total
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.RunCover
