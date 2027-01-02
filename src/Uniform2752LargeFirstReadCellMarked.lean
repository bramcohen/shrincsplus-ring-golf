import Uniform2752LargeFirstReadCellSum

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Uniform2752InteriorBandTariff Donor Contacts.Sieve Contacts.Sieve.Columns.Fanout
namespace Board

theorem cell_marked (w : Path) (s : ℕ) (K : Consts) (T : Terms) (P : ℕ → ℚ)
    (p : Fin 8 → ℚ) (p0 : ∀ i, 0 ≤ p i) (nn : ∀ i, 0 ≤ P i)
    (pay : ∀ x ∈ retainedPool s, P (cellPoint w s x).1 ≤ p (kind x))
    (a : ℕ × ℕ → ℚ) (α : Fin 8 → ℚ) (H : ℚ)
    (eq : ∀ x ∈ retainedPool s, a (cellPoint w s x) = α (kind x))
    (marked : ∀ k : Later.Counts, 1 ≤ ∑ i, k i → (∑ i, k i) ≤ 4 →
      Later.charge K.weight T p k ≤ H * Later.units α k)
    (J : Finset Key) (ne : J.Nonempty)
    (hit : ∃ m ∈ Later.family id (retainedPool s) T, J ⊆ m) :
    (∑ m ∈ (Later.family id (retainedPool s) T).filter (fun m => J ⊆ m),
      cellBill w s K T P m) ≤ H * ∏ x ∈ J, a (cellPoint w s x) := by
  obtain ⟨m,hm,hj⟩ := hit
  have sub : J ⊆ retainedPool s := hj.trans (mem_powerset.mp (mem_filter.mp hm).1)
  have small : J.card ≤ 4 := (card_le_card hj).trans (mem_filter.mp hm).2.2.1
  have price_eq : (∏ x ∈ J, a (cellPoint w s x)) = Later.units α (Later.shape id J) := by
    rw [← Later.factors]
    exact prod_congr rfl fun x hx => eq x (sub hx)
  rw [price_eq]
  exact (cell_bound w s K T P p p0 nn pay J).trans
    (marked _ (by rw [shape_size]; exact card_pos.mpr ne) (by rwa [shape_size]))

#print axioms cell_marked
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
