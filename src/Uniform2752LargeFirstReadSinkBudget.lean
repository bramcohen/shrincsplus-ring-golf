import Uniform2752LargeFirstReadSinkRate
import Uniform2752LargeFirstReadTollTotal

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Board
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

section
variable {H B N : Type} {h : ℕ} {t : Timeline} {c : Change} {p : Tariff} {k : Fin 3}
  [Fintype N] [DecidableEq H] [DecidableEq B] [DecidableEq N]
  (r : Ticket) (x : p.History k t c) (law : Fin 11 → Law)
  (g : ℚ) (P : Board t c H B N h → ℚ)

theorem sink_total (nn : ∀ z, 0 ≤ P z)
    (guard : ∀ i, P (sink (.inl i)) ≤ g)
    (runs : ∀ a, P (sink (.inr (.inl a))) ≤ runRate r x law a)
    (decline : ∀ a, P (sink (.inr (.inr a))) ≤ 1/2) :
    Donor.plain P sinks ≤
      g^h * (((∏ z, Rank.orderedPrice (law z) (compulsory c z)
        (t.state z.castSucc) (t.arrivals z)) * (1/2 : ℚ)^Fintype.card (Fixed c) *
        ∏ a, (1 / (p.volume k t r c x a : ℚ))) * (1/2 : ℚ)^Fintype.card N) := by
  rw [Donor.plain,sinks,prod_image sink_inj.injOn,← run_total]
  let f : Fin h ⊕ Runs t c ⊕ N → ℚ :=
    Sum.elim (fun _ => g) (Sum.elim (runRate r x law) (fun _ => 1/2))
  refine le_trans (b := ∏ i, f i) (prod_le_prod (fun _ _ => nn _) ?_) ?_
  · rintro (i|a|n) _
    · exact guard i
    · exact runs a
    · exact decline n
  · simp only [f,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,prod_const,
      card_univ,Fintype.card_fin,le_refl]
end

variable {H B N : Type} {h : ℕ} {t : Timeline} {c : Change} {p : Tariff} {k : Fin 3}
  [Fintype N] [DecidableEq H] [DecidableEq B] [DecidableEq N]
  (r : Ticket) (x : p.History k t c) (j : ℕ) (M : Fin 11 → Miss)
  (P : Board t c H B N h → ℚ)

private theorem combine {a b g o f n w z : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : 0 ≤ g) (hw : 0 ≤ w) (hf : 0 ≤ f) (hn : 0 ≤ n)
    (e : b * o ≤ z) (s : ℚ) (hs : s ≤ g * (o * f * w * n)) :
    a * b * s ≤ a * f * n * g * z * w := by
  refine (mul_le_mul_of_nonneg_left hs (mul_nonneg ha hb)).trans ?_
  rw [show a * b * (g * (o * f * w * n)) = a * f * n * g * (b * o) * w by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e (by positivity)) hw

theorem sink_budget (hc : timed c) (ok : passing j t M) (unit : (p.rates k).price j = 1)
    (nn : ∀ z, 0 ≤ P z)
    (guard : ∀ i, P (sink (.inl i)) ≤ (p.terminalRate t : ℚ) / 2048)
    (runs : ∀ a, P (sink (.inr (.inl a))) ≤ runRate r x (p.rates k).law a)
    (decline : ∀ a, P (sink (.inr (.inr a))) ≤ 1/2)
    (a front : ℚ) (ha : 0 ≤ a)
    (eq : a * (1/2 : ℚ)^Fintype.card (Fixed c) * (1/2 : ℚ)^Fintype.card N = front) :
    a * (∏ s : ↥(paidDates j M c), (p.rates k).price s.val) * Donor.plain P sinks ≤
      front * ((p.terminalRate t : ℚ) / 2048)^h * (∏ z, p.netPrice k t c j z (M z)) *
        ∏ y, (1 / (p.volume k t r c x y : ℚ)) := by
  rw [← eq]
  exact combine ha (prod_nonneg fun s _ => (p.rates k).nonneg s.val)
    (by positivity) (prod_nonneg fun _ _ => by positivity) (by positivity) (by positivity)
    (toll_total p k j t M hc ok unit) _
    (sink_total r x (p.rates k).law _ P nn guard runs decline)

end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
