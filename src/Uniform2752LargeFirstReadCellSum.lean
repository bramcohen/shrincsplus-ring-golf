import Uniform2752LargeFirstReadCellPoint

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

def cellBill (w : Path) (s : ℕ) (K : Consts) (T : Terms) (P : ℕ → ℚ)
    (m : Finset Key) : ℚ :=
  Later.coeff K.weight T (Later.shape id m) * ∏ x ∈ m, P (cellPoint w s x).1

theorem cell_bound (w : Path) (s : ℕ) (K : Consts) (T : Terms) (P : ℕ → ℚ)
    (p : Fin 8 → ℚ) (p0 : ∀ i, 0 ≤ p i) (nn : ∀ i, 0 ≤ P i)
    (pay : ∀ x ∈ retainedPool s, P (cellPoint w s x).1 ≤ p (kind x))
    (J : Finset Key) :
    (∑ m ∈ (Later.family id (retainedPool s) T).filter (fun m => J ⊆ m),
      cellBill w s K T P m) ≤ Later.charge K.weight T p (Later.shape id J) := by
  have h := Later.actual_bound (k := id) (S := retainedPool s)
    (fun x hx => (mem_filter.mp hx).2.1) Function.injective_id.injOn
    K.weight T (fun x => P (cellPoint w s x).1) p p0
    (fun x hx => ⟨nn _,pay x hx⟩) J
  refine le_trans (le_of_eq ?_) h
  exact sum_congr (by ext m; simp) (fun _ _ => rfl)

theorem cell_total (w : Path) (s : ℕ) (K : Consts) (T : Terms) (P : ℕ → ℚ)
    (p : Fin 8 → ℚ) (p0 : ∀ i, 0 ≤ p i) (nn : ∀ i, 0 ≤ P i)
    (pay : ∀ x ∈ retainedPool s, P (cellPoint w s x).1 ≤ p (kind x)) :
    0 ≤ (∑ m ∈ Later.family id (retainedPool s) T, cellBill w s K T P m) ∧
    (∑ m ∈ Later.family id (retainedPool s) T, cellBill w s K T P m) ≤
      Later.charge K.weight T p 0 := by
  constructor
  · exact sum_nonneg fun _ _ => mul_nonneg (Later.coeff_nonneg ..) (prod_nonneg fun _ _ => nn _)
  have empty : Later.shape (id : Key → Key) ∅ = 0 := by
    funext i
    simp [Later.shape,Later.counts,Later.part]
  simpa [empty] using cell_bound w s K T P p p0 nn pay ∅

#print axioms cell_bound
#print axioms cell_total
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
