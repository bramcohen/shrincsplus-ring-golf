import Uniform2752LargeFirstReadStable
import Uniform2752LargeFirstReadAcquire
import Uniform2752InteriorBandLevelValue

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset Retained.Prefix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem first_falling {G X : Type} [DecidableEq X] [Fintype G] [DecidableEq G]
    (v : G → X) (inj : Function.Injective v) (p : X → ℚ) (nn : ∀ x, 0 ≤ p x)
    (r : ℕ) (order : G → ℕ)
    (cap : ∀ a, p (v a) ≤ ((r - (beforeSet (localKey order) univ a).card : ℕ) : ℚ) / 2048) :
    plain p (univ.image v) ≤
      (Contacts.Sieve.Small.fallNat r (Fintype.card G) : ℚ) / 2048^(Fintype.card G) := by
  rw [plain,prod_image inj.injOn]
  refine (prod_le_prod (fun a _ => nn _) (fun a _ => cap a)).trans (le_of_eq ?_)
  rw [prod_div_distrib,prod_const,card_univ]
  rw [before_prod _ _ (fun j => ((r-j : ℕ) : ℚ)) (local_injective order).injOn,
    card_univ,Contacts.Sieve.Small.fallNat,Nat.cast_prod]

#print axioms first_falling
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
