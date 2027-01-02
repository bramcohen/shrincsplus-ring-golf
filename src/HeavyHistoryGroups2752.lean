import HeavyHistoryMix2752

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

variable (v : Data) (k : Fin 3) (j : ℕ) (l : Timeline) (f a : Setting)

open _root_.Uniform2752.Heavy.Middle.Contact (charge)

inductive GroupBound (m F : ℚ) : Prop where
  | of_rows {I : Type} [Fintype I] (b : Fin 11 → Read.Word) (mass : I → ℚ)
      (c : I → History l f → ℚ)
      (cover : m ≤ ∑ i, mass i)
      (row : ∀ i, mass i = ∑ x, c i x * charge (plan v k l f) (lengthRead l f b x))
      (column : ∀ x, (∑ i, c i x) ≤ F * price v k j l f a b x *
        (∏ z, (plan v k l f z).rate) / 2^(lengthRead l f b x))

theorem group_le {m F : ℚ} (h : GroupBound v k j l f a m F) :
    m ≤ F * total v k j l f a := by
  cases h with
  | of_rows b mass c cover row column =>
    exact cover.trans (history_bound v k j l f a b F mass c row column)

inductive Groups (p A : ℚ) : Prop where
  | cover {G : Type} [Fintype G] (m F : G → ℚ)
      (enough : p ≤ ∑ g, m g) (cap : ∑ g, F g ≤ A)
      (bounds : ∀ g, GroupBound v k j l f a (m g) (F g))

theorem groups_le {p A : ℚ} (h : Groups v k j l f a p A) :
    p ≤ A * total v k j l f a := by
  cases h with
  | cover m F enough cap bounds =>
    refine enough.trans ((sum_le_sum fun g _ => group_le v k j l f a (bounds g)).trans ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right cap (total_nn ..)

#print axioms group_le
#print axioms groups_le
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
