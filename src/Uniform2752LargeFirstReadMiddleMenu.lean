import Uniform2752LargeFirstReadCellPoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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

end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
