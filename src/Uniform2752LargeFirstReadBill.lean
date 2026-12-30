import Uniform2752LargeFirstReadPay

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
namespace Reads
variable (b : p.Reads k t r S c x I P N) (D : Finset I) (h : b.Valid D)

variable [Fintype P] [Fintype N] [DecidableEq P] [DecidableEq N] [Subsingleton N]
    {n : ℕ} (e : Fin n ≃ Visits t c P N) (m : ℕ)
    (M A : Finset P) (guard : P → Bool)


def bill : ℚ :=
  Donor.direct b.allowed (b.rateAt e m M guard) (b.donor A) (A.image Sum.inl) univ

theorem bill_nn : 0 ≤ b.bill e m M A guard :=
  sum_nonneg fun _ _ => Donor.charge_nonneg (b.rate_nn e m M guard) (b.donor_nn A) _ _

theorem count [Fintype I] (hq : 0 < q) (adm : FirstCover.admissible k q m t)
    (sorted : Monotone (fun z => priority (b.loc (e z))))
    (properties : D.Nonempty → b.Valid D ∧ b.Layout D M A guard)
    (same : ∀ i ∈ D, ∀ z, (b.tape i z).1 = Event.owner k r ↔ z ∈ S)
    (recover : ∀ i ∈ D, ∀ j ∈ D, b.tape i = b.tape j →
      (∀ a, b.pick a i = b.pick a j) → i = j) :
    (D.card : ℚ) / Fintype.card (Fin q → Donor.Tape45 (Event.width k)) ≤
      Retained.Prefix.share (Event.width k) q S.card * b.bill e m M A guard := by
  rcases D.eq_empty_or_nonempty with zero|live
  · rw [zero,card_empty,Nat.cast_zero,zero_div]
    exact mul_nonneg (by unfold Retained.Prefix.share;positivity) (b.bill_nn _ _ _ _ _)
  obtain ⟨valid,layout⟩ := properties live
  have hw : Event.width k ≤ 2049 := (Event.limits k).2.trans (by decide)
  have width : 2 ≤ Event.width k := by fin_cases k <;> decide
  have paid := b.paid D valid e m M A guard layout sorted
  exact b.direct_count D valid (Event.owner k r) (b.rateAt e m M guard) (b.donor A)
    (b.rate_nn e m M guard) (b.donor_nn A) hw width hq rfl same recover
    (A.image Sum.inl) b.allowed (b.allowed_of_ne A) e sorted
    (b.rates D valid e sorted m _ _ adm live (b.donor_nn A) paid)

#print axioms count
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
