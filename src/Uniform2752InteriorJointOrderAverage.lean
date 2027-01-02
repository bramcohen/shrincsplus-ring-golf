import Uniform2752InteriorJointStableDates

/-! JointStableDates2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival.DatedOrders
open Finset Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A : Type} [Fintype A] [DecidableEq A] (E : Fin 4 → Finset A)

theorem listingCard : Fintype.card (∀ i, Listing (E i)) =
    ∏ i, (E i).card.factorial := by
  rw [Fintype.card_pi]
  apply prod_congr rfl
  intro i _
  let e : Listing (E i) := Fintype.equivOfCardEq (by simp)
  rw [Fintype.card_equiv e,Fintype.card_fin]

theorem orderAverage {n m : ℕ} (bound : ∀ i, (E i).card ≤ n)
    (size : Fintype.card (Tagged E) = m)
    (H : (Fin 4 → InjTuple n A) → ℚ) (F : (Fin m ≃ Tagged E) → ℚ)
    (same : ∀ d : Fin m → Fin 4, ∀ h : correct d (dateOf E), ∀ p,
      F (assembleBy (stable E d h p)) = H (fun i => listTuple (E i) (bound i) (p i))) :
    (∑ x, (∏ i, orderMass (E i) (x i)) * H x) = (∑ e, F e) / (m.factorial : ℚ) := by
  let e : Fin m ≃ Tagged E := Fintype.equivOfCardEq ((Fintype.card_fin m).trans size.symm)
  have eq := interleaveAvg e (dateOf E) (stable E) F
    (fun p => H (fun i => listTuple (E i) (bound i) (p i))) same
  rw [Fintype.card_fin,listingCard,Nat.cast_prod] at eq
  rw [tupleOrders E bound H]
  exact eq.symm

#print axioms listingCard
#print axioms orderAverage
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival.DatedOrders
