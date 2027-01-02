import HeavyHistoryProduct2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

variable (v : Data) (k : Fin 3) (j : ℕ) (l : Fin 11 → Entry)
  (f a : Fin 11 → Option (Fin 4)) (b : Fin 11 → Read.Word)

open _root_.Uniform2752.Heavy.Middle.Contact (contacts charge)

theorem history_bound {I : Type} [Fintype I] (F : ℚ) (mass : I → ℚ)
    (c : I → History l f → ℚ)
    (row : ∀ i, mass i = ∑ x, c i x * charge (plan v k l f) (lengthRead l f b x))
    (column : ∀ x, (∑ i, c i x) ≤ F * price v k j l f a b x *
        (∏ z, (plan v k l f z).rate) / 2^(lengthRead l f b x)) :
    ∑ i, mass i ≤ F * total v k j l f a := by
  rw [← total_eq v k j l f a b]
  exact contacts (fun _ => plan v k l f) (lengthRead l f b) F mass c
    (price v k j l f a b) row column

theorem total_nn : 0 ≤ total v k j l f a :=
  prod_nonneg fun _ _ => bill_nn ..

#print axioms history_bound
#print axioms total_nn
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
