import Alias29ContactsPairChannels
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

def slotIndex (q d e : ℕ) := e+(q+1)*(d-e)
theorem slotBounds (q d e : ℕ) (v : e≤d) (h : d≤q) :
    slotIndex q d e < (q+1)^2 ∧ slotIndex q d e%(q+1)=e ∧ slotIndex q d e/(q+1)=d-e := by
  unfold slotIndex
  have y := Nat.mul_le_mul_left (q+1) (show d-e≤q by omega)
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : e<q+1),
    Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega : e<q+1),zero_add,pow_two,mul_add _ q 1]
  omega

theorem collectSlots (q m : ℕ) (h : m≤q) (f : ℕ → ℕ → ℕ)
    (z : ∀ e l, m<e+l → f e l=0) :
    ∑ n ∈ range ((q+1)^2), f (n%(q+1)) (n/(q+1)) =
      ∑ d ∈ range (m+1), ∑ e ∈ range (d+1), f e (d-e) := by
  let T := (range ((q+1)^2)).filter fun n => n%(q+1)+n/(q+1) ≤ m
  have o : (∑ n ∈ range ((q+1)^2), f (n%(q+1)) (n/(q+1))) =
      ∑ n ∈ T, f (n%(q+1)) (n/(q+1)) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n y r
    exact z _ _ (lt_of_not_ge fun e => r (mem_filter.mpr ⟨y,e⟩))
  rw [o,sum_sigma']
  symm
  let g := fun a : Σ _ : ℕ, ℕ => slotIndex q a.1 a.2
  apply sum_bij' (fun a _ => g a)
    (fun n _ => ⟨n%(q+1)+n/(q+1),n%(q+1)⟩)
  · rintro ⟨d,e⟩ t
    simp only [mem_sigma,mem_range] at t
    obtain ⟨x,y,w⟩ := slotBounds q d e (by omega) (by omega)
    exact mem_filter.mpr ⟨mem_range.mpr x,by change slotIndex q d e%(q+1)+slotIndex q d e/(q+1) ≤ m;omega⟩
  · intro n t
    have := (mem_filter.mp t).2
    simp only [mem_sigma,mem_range];exact ⟨Nat.lt_succ_of_le this,Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩
  · rintro ⟨d,e⟩ t
    simp only [mem_sigma,mem_range] at t
    obtain ⟨x,y,w⟩ := slotBounds q d e (by omega) (by omega)
    simp [g,y,w,Nat.add_sub_of_le (by omega : e≤d)]
  · intro n t
    simp only [g,slotIndex,Nat.add_sub_cancel_left,Nat.mod_add_div]
  rintro ⟨d,e⟩ t
  simp only [mem_sigma,mem_range] at t
  obtain ⟨x,y,w⟩ := slotBounds q d e (by omega) (by omega)
  simp only [g,y,w]
#print axioms collectSlots
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
