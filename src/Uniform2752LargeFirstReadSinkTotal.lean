import Uniform2752LargeFirstReadSinkRate

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace Board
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

#print axioms sink_total
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
