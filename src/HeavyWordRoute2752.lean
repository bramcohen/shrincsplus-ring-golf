import HeavyWordMonotone2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff

variable {q : ℕ} (v : Data) (k : Fin 3) (j : ℕ)

theorem scalar_price_le (a : Bucket q) (r : Ticket) :
    scalarPrice k a r j (rates (exactData v) k j) ≤ scalarPrice k a r j (rates v k j) := by
  let u : Amount := (initial k q (boundaryState k a r j 0),0)
  have nn : 0 ≤ u := ⟨(start_nn k q).1 _,le_rfl⟩
  let x := fun (p : Data) (z : Fin 11) => localRates (rates p k j) j z (physicalPath k a r j z)
  have step := fold_le (x (exactData v)) (x v) (fun _ => local_nn ..)
    (fun _ => local_le v k j _ _) u u nn le_rfl
  exact mul_le_mul_of_nonneg_right step.2 (v.guard_nn _ _)

theorem route_bound (G : Bucket q → Ticket → Prop) (w : Bucket q → Ticket → ℚ)
    (e : ℕ) (contact : ∀ a r, G a r → allowed (physical k q) a r →
      (∀ z, MiddleBook.test k z (physicalPath k a r j z) ≤ e) →
      routeMass k j G w (physicalPath k a r j) ≤
        scalarPrice k a r j (rates (exactData v) k j)) :
    (avg fun a => avg fun r =>
      if G a r ∧ atPeak k false (decide (k.val = 1 ∧ q = 29)) e a r then w a r else 0) ≤
      exactBill (schedule k j (rates v k j)) k q (extra k q) e := by
  exact route_value k j G w e (rates v k j) v.guard_nn fun a r g ok tests =>
    (contact a r g ok tests).trans (scalar_price_le v k j a r)

#print axioms scalar_price_le
#print axioms route_bound
end WordTariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
