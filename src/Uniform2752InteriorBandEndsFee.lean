import Uniform2752InteriorBandEndsProfile
import Uniform2752InteriorBandSurcharges

/-! The fee of the two endpoint tags is exactly the product of
direct surcharges after clearing the common factor 13 times 7. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Profile
open Finset Direct
open scoped Classical
noncomputable section
set_option autoImplicit false

def left (i : ℕ) : ℚ := (↑(max 13 (2^(i+1)-1) : ℕ) : ℚ) / 13
def right (i : ℕ) : ℚ := (↑(max 7 (2^i-1) : ℕ) : ℚ) / 7

theorem factor (x : Arc) :
    surcharge x = left (if far x then x.1.val+1 else 0) *
      right (if near x then x.1.val+1 else 0) := by
  have l : left 0 = 1 := by norm_num [left]
  have r : right 0 = 1 := by norm_num [right]
  by_cases a : far x
  · have b : ¬near x := by
      unfold far at a
      unfold near
      rw [a]
      exact (by positivity : 0 < (2:ℕ)^x.1.val).ne
    simp only [a,b,if_true,if_false,r,mul_one]
    simp [surcharge,base,divisor,a,left]
  by_cases b : near x
  · simp [a,b,l,surcharge,base,divisor,right]
  simp [a,b,l,r,surcharge,base,divisor]

theorem side_prod {S : Finset Arc} (m : Minimal S) (valid : S ⊆ arcs)
    (f : Arc → Prop) [DecidablePred f] (side : f = far ∨ f = near)
    (g : ℕ → ℚ) (unit : g 0 = 1) :
    ∏ x ∈ S, g (if f x then x.1.val+1 else 0) = g (tag f S) := by
  by_cases has : ∃ x ∈ S, f x
  · obtain ⟨x,hx,a⟩ := has
    rw [present m valid side hx a,prod_eq_single_of_mem x hx,if_pos a]
    intro y hy ne
    rw [if_neg (fun b => ne (alone m valid side hy hx b a)),unit]
  rw [(zero f S).mpr has,unit]
  exact prod_eq_one fun x hx => by rw [if_neg (fun h => has ⟨x,hx,h⟩),unit]

theorem charged {S : Finset Arc} (m : Minimal S) (valid : S ⊆ arcs) :
    Family.premium S = left (tag far S) * right (tag near S) := by
  have full : Family.premium S = ∏ x ∈ S, surcharge x := by
    apply prod_subset (filter_subset _ _)
    intro x hx miss
    have a : interior x := by simpa [retained,hx] using miss
    have l : ¬far x := a.2.1.ne'
    have r : ¬near x := a.2.2.ne
    simp [surcharge,base,divisor,l,r]
  rw [full]
  simp only [factor,prod_mul_distrib]
  rw [side_prod m valid far (Or.inl rfl) left (by norm_num [left]),
    side_prod m valid near (Or.inr rfl) right (by norm_num [right])]

#print axioms charged
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Profile
