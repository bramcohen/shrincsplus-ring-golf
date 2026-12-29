import Uniform2752InteriorBandActual
import Uniform2752InteriorBandPeak

/-! The matching upper bound for exactly the family and
coefficients used in the pointwise coverage proof. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
open Finset Uniform2752InteriorBandTariff Columns.Fanout
open scoped Classical
noncomputable section
set_option autoImplicit false

def charge (u : ℕ) (T : Terms) (p : Kind → ℚ) (j : Counts) :=
  total (keys T) peak (coeff u T) p j

theorem actual_bound {X : Type} {k : X → Key} {S : Finset X}
    (validAt : ∀ x ∈ S, Grid.valid (k x)) (inj : Set.InjOn k S)
    (u : ℕ) (T : Terms) (P : X → ℚ) (p : Kind → ℚ) (p0 : ∀ i, 0 ≤ p i)
    (pay : ∀ x ∈ S, 0 ≤ P x ∧ P x ≤ p (kind (k x))) (J : Finset X) :
    ∑ m ∈ (family k S T).filter (fun m => J ⊆ m),
      coeff u T (shape k m) * (∏ x ∈ m, P x) ≤ charge u T p (shape k J) := by
  exact sum_bound (F := family k S T) validAt inj
    (fun _ hm => mem_powerset.mp (mem_filter.mp hm).1)
    (fun _ hm => (mem_filter.mp hm).2.1)
    (keys T) peak (fun K _ => peak_top K) (fun _ hm => (mem_filter.mp hm).2.2.2)
    P p p0 pay (fun m => coeff u T (shape k m)) (coeff u T) (fun _ _ => coeff_nonneg _ _ _) (fun _ _ => le_rfl) J

#print axioms actual_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
