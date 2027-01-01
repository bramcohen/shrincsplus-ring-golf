import Uniform2752LargeFirstReadCellMarked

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

theorem middle_menu (w : Path) (j s : ℕ) (lo : j < s) (hi : s < 36)
    (K : Consts) (T : Terms) (P : ℕ → ℚ)
    (p : Fin 8 → ℚ) (p0 : ∀ i, 0 ≤ p i) (nn : ∀ i, 0 ≤ P i)
    (pay : ∀ x ∈ retainedPool s, P (cellPoint w s x).1 ≤ p (kind x))
    (a : ℕ × ℕ → ℚ) (α : Fin 8 → ℚ) (H : ℚ)
    (ha : ∀ z, 0 ≤ a z) (hn : 0 ≤ H)
    (eq : ∀ x ∈ retainedPool s, a (cellPoint w s x) = α (kind x))
    (all : P s + P (s+1) + Later.charge K.weight T p 0 ≤ H)
    (left : P s ≤ H * a (s,siteD w s))
    (right : P (s+1) ≤ H * a (s+1,siteO w s))
    (marked : ∀ k : Later.Counts, 1 ≤ ∑ i, k i → (∑ i, k i) ≤ 4 →
      Later.charge K.weight T p k ≤ H * Later.units α k) :
    pointMenu w j s K T P a H := by
  intro R
  obtain ⟨nnSum,sumLe⟩ := cell_total w s K T P p p0 nn pay
  have bill := (add_le_add_right sumLe (P s + P (s+1))).trans all
  have both := (le_add_of_nonneg_right nnSum).trans bill
  have bound := menu_transfer (s,siteD w s) (s+1,siteO w s) (by simp)
    (cellPoint w s) (cellPoint_injective w s) (cellPoint_sep w s)
    (Later.family id (retainedPool s) T) (cellBill w s K T P)
    (fun z => P z.1) a H hn ha both left right bill
    (cell_marked w s K T P p p0 nn pay a α H eq marked) R
  rw [Refresh.menu,if_neg (not_lt.mpr lo.le),if_pos hi,
    sum_insert (by simp),sum_insert (by simp),← add_assoc,
    sum_image (by intro x _ y _ h; simpa using h)]
  have free (i : Bool) : pricePick K T (.inl i) = 1 := rfl
  simp only [free,pickSites,prod_singleton,one_mul]
  refine le_trans (le_of_eq ?_) bound
  refine congrArg (_ + ·) (sum_congr rfl fun m _ => ?_)
  change (if R ⊆ m.image (cellPoint w s) then
    Later.coeff K.weight T (Later.shape id m) *
      ∏ z ∈ m.image (cellPoint w s), P z.1 else 0) = _
  rw [prod_image (cellPoint_injective w s).injOn]
  rfl

#print axioms middle_menu
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
