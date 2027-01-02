import Uniform2752S1bRankPacking
import Uniform2752RetainedPhysicalPrices
import Uniform2752LargeFirstReadBoardReserveSites
import Uniform2752LargeFirstReadBoardReserveRuns
import Uniform2752LargeFirstReadTripleAge
import Uniform2752LargeFirstReadAccountCases
import Uniform2752LargeFirstReadTransportPath
import Uniform2752LargeFirstReadTransportPaying
import Uniform2752LargeFirstReadMenuUnits
import Uniform2752LargeFirstReadLateMenu
import Uniform2752LargeFirstReadMiddleMenu
import Uniform2752LargeFirstReadBeforeMenu
import Uniform2752LargeFirstReadWireDates
import Uniform2752LargeFirstReadNearReserve

/-! Generic `(k, q)` wire, menu, transport, and row-bound bridge for S1b (`FirstCover`/`Tables`).
Parametrized by `CellData` (`datedRow`, `rates`, `donorRow`), eliminating all hardcoded `(1, 29)`
and `Recorded.*` references. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b
open Finset FirstCover SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open FirstCover.Tariff FirstCover.Tariff.Board FirstCover.UnionLaw
open FirstCover.Rank.Packed FirstCover.Rank.Packed.S1b
open Uniform2752InteriorBandTariff Uniform2752InteriorBandTariffCheck (TK)
open Uniform2752InteriorBandSieveUpperRef (upperRef SCALE)
open Contacts.Sieve Contacts.Sieve.Small.FirstBooks Contacts.Sieve.Large
open Contacts.Sieve.Columns Contacts.Sieve.Columns.Fanout
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

/-- Per-cell numerical tables for one `(k, q)` cell. -/
structure CellData where
  datedRow : ℕ → ℕ → Bool → ℕ
  rates : ℕ → ℕ → Bool → Raw
  donorRow : ℕ → ℕ → Bool → ℕ

namespace CellData
variable (D : CellData)

def dated (e j : ℕ) (b : Bool) (s : ℕ) : ℕ :=
  (D.datedRow e j b >>> (16 * s)) % 65536

def firstWindow (e j : ℕ) (b : Bool) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => max (D.dated e j b (s + l + 1)) (D.firstWindow e j b s l)

theorem firstWindow_le (e j : ℕ) (b : Bool) (s l t : ℕ) (lo : s + 1 ≤ t) (hi : t ≤ s + l) :
    D.dated e j b t ≤ D.firstWindow e j b s l := by
  induction l with
  | zero => omega
  | succ l ih =>
    unfold firstWindow
    by_cases eq : t = s + l + 1
    · rw [eq]; exact le_max_left _ _
    · exact (ih (by omega)).trans (le_max_right _ _)

def firstRate (e j : ℕ) (b : Bool) : ℕ :=
  D.firstWindow e j b j (if b then 2 else 6)

theorem dated_le (e j : ℕ) (b : Bool) (t : ℕ) (lo : j + 1 ≤ t)
    (hi : t ≤ j + if b then 2 else 6) :
    D.dated e j b t ≤ D.firstRate e j b :=
  D.firstWindow_le e j b j (if b then 2 else 6) t lo hi

def price (e j : ℕ) (b : Bool) : Tariff := tariff8 (D.rates e j b)

def donor (e j : ℕ) (b : Bool) (s i : ℕ) : ℕ :=
  (D.donorRow e j b >>> (26 * (10 * s + i))) % 2 ^ 26

def alpha (e j : ℕ) (b : Bool) (s i : ℕ) : ℚ := (D.donor e j b s i : ℚ) / 2 ^ 25

def tenPrices (e j : ℕ) (b : Bool) (s : ℕ) : Fanout.Prices :=
  fun i => D.alpha e j b s i.val

theorem ten_nn (e j : ℕ) (b : Bool) (s : ℕ) (i : Fin 10) : 0 ≤ D.tenPrices e j b s i := by
  unfold tenPrices alpha; positivity

def spot (e j : ℕ) (b : Bool) (s : ℕ) : ℚ := (D.dated e j b s : ℚ) / 65536

theorem spot_nn (e j : ℕ) (b : Bool) (s : ℕ) : 0 ≤ D.spot e j b s := by
  unfold spot; positivity

def fee (e j : ℕ) (b : Bool) (s : ℕ) : ℚ := ((D.price e j b).price s : ℚ) / 2 ^ 88

theorem fee_nn (e j : ℕ) (b : Bool) (s : ℕ) : 0 ≤ D.fee e j b s := by
  unfold fee; positivity

def askY (e j : ℕ) (b : Bool) (s : ℕ) (i : Fin 8) : ℕ :=
  max 32 (max (D.dated e j b (s + 9 - i.val))
    (if i.val = 0 then 0 else D.dated e j b (s + 10 - i.val)))

def cellQuote (e j : ℕ) (b : Bool) (s : ℕ) (i : Fin 8) : ℚ :=
  (D.askY e j b s i : ℚ) / 65536

theorem quote_nn (e j : ℕ) (b : Bool) (s : ℕ) (i : Fin 8) : 0 ≤ D.cellQuote e j b s i := by
  unfold cellQuote; positivity

theorem ask_bound (e j : ℕ) (b : Bool) (s : ℕ) (x : Cell) :
    D.dated e j b (s + 2 + x.1.val) ≤ D.askY e j b s (kind x) := by
  unfold askY
  refine le_trans ?_ (le_max_right _ _)
  unfold kind
  split
  · next lt =>
    refine le_trans ?_ (le_max_left _ _)
    exact le_of_eq (congrArg (D.dated e j b) (by simp only; omega))
  · by_cases z : x.1.val = 7
    · refine le_trans ?_ (le_max_left _ _)
      exact le_of_eq (congrArg (D.dated e j b) (by omega))
    · refine le_trans ?_ (le_max_right _ _)
      rw [if_neg (by omega)]
      exact le_of_eq (congrArg (D.dated e j b) (by omega))

theorem cell_quote (w : Path) (e j : ℕ) (b : Bool) (s : ℕ) (x : Cell) :
    D.spot e j b (cellPoint w s x).1 ≤ D.cellQuote e j b s (kind x) := by
  unfold spot cellQuote
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (D.ask_bound e j b s x)) (by norm_num)

def preCheck (e j : ℕ) (b : Bool) (s : ℕ) : Bool :=
  let x := D.dated e j b s
  let y := D.dated e j b (s + 1)
  let h := (D.price e j b).price s
  decide (x * 2 ^ 72 + y * 2 ^ 72 ≤ h ∧
    x * 2 ^ 72 * 2 ^ 25 ≤ h * D.donor e j b s 0 ∧
    y * 2 ^ 72 * 2 ^ 25 ≤ h * D.donor e j b s 1)

def latePeak (e j : ℕ) (b : Bool) (s : ℕ) : ℕ := D.firstWindow e j b (s + 1) (44 - s)

def lateCheck (e j : ℕ) (b : Bool) (s : ℕ) : Bool :=
  let r := D.latePeak e j b s
  let h := (D.price e j b).price s
  decide (0 < r ∧ r ≤ 65536 ∧
    (D.dated e j b s + D.dated e j b (s + 1)) * 2 ^ 72 +
      Contacts.EndTree.price (2 ^ 88) 65536 (44 - s) r ≤ h)

def sideCheck (e j : ℕ) (b : Bool) : Bool :=
  decide ((D.price e j b).price j = 2 ^ 88) &&
  (List.range j).all (D.preCheck e j b) &&
  (List.range 8).all fun i => D.lateCheck e j b (36 + i)

theorem side_spec {e j : ℕ} {b : Bool} (h : D.sideCheck e j b = true) :
    (D.price e j b).price j = 2 ^ 88 ∧
    (∀ s < j, D.preCheck e j b s = true) ∧
    (∀ s, 36 ≤ s → s < 44 → D.lateCheck e j b s = true) := by
  simp only [sideCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1.1, h.1.2, fun s lo hi => ?_⟩
  have := h.2 (s - 36) (by omega)
  rwa [show 36 + (s - 36) = s by omega] at this

/-! ### Menu pricing -/

def column (q z u d : ℕ) (e j : ℕ) (b : Bool) (s : ℕ) (c : Later.Counts) : ℚ :=
  Later.charge TK.weight (Refresh.termList TK q z u d s) (D.cellQuote e j b s) c

structure Selection (q z u d : ℕ) (e j : ℕ) (b : Bool) (s : ℕ) : Prop where
  total : D.spot e j b s + D.spot e j b (s + 1) + D.column q z u d e j b s 0 ≤ D.fee e j b s
  direct : D.spot e j b s ≤ D.fee e j b s * D.alpha e j b s 0
  other : D.spot e j b (s + 1) ≤ D.fee e j b s * D.alpha e j b s 1
  marked : ∀ c : Later.Counts, 1 ≤ ∑ i, c i → (∑ i, c i) ≤ 4 →
    D.column q z u d e j b s c ≤ D.fee e j b s * Later.units (fun i => D.alpha e j b s (2 + i.val)) c

theorem direct_density (T : ℕ → Terms) (w : Path) (e j : ℕ) (b : Bool) (s : ℕ) (hi : s < 36) :
    density w j T (D.tenPrices e j b) s (s, siteD w s) = D.alpha e j b s 0 ∧
    density w j T (D.tenPrices e j b) s (s + 1, siteO w s) = D.alpha e j b s 1 := by
  simp only [density, if_pos hi]
  exact ⟨port_price w s (D.tenPrices e j b s) (.inl false) trivial,
    port_price w s (D.tenPrices e j b s) (.inl true) trivial⟩

theorem middle_physical (q z u d : ℕ) (w : Path) (e j : ℕ) (b : Bool) (s : ℕ)
    (lo : j < s) (hi : s < 36) (h : D.Selection q z u d e j b s) :
    let T := Refresh.termList TK q z u d
    pointMenu w j s TK (T s) (D.spot e j b)
      (density w j T (D.tenPrices e j b) s) (D.fee e j b s) := by
  intro T
  obtain ⟨hd, ho⟩ := D.direct_density T w e j b s hi
  refine middle_menu w j s lo hi TK (T s) (D.spot e j b)
    (D.cellQuote e j b s) (D.quote_nn e j b s) (D.spot_nn e j b) (D.cell_quote w e j b s)
    _ (fun i => D.alpha e j b s (2 + i.val)) _
    (density_nn w j T _ (D.ten_nn e j b) s) (D.fee_nn e j b s) ?_
    h.total (by rw [hd]; exact h.direct) (by rw [ho]; exact h.other) h.marked
  intro x hx
  rw [density, if_pos hi]
  exact port_price w s (D.tenPrices e j b s) (.inr x) hx

theorem before_physical (T : ℕ → Terms) (w : Path) (e j : ℕ) (b : Bool) (s : ℕ)
    (lo : s < j) (hi : s < 36) (h : D.preCheck e j b s = true) :
    pointMenu w j s TK (T s) (D.spot e j b)
      (density w j T (D.tenPrices e j b) s) (D.fee e j b s) := by
  simp only [preCheck, decide_eq_true_eq] at h
  obtain ⟨hd, ho⟩ := D.direct_density T w e j b s hi
  have htot : D.spot e j b s + D.spot e j b (s + 1) ≤ D.fee e j b s := by
    have le := menu_units (D.dated e j b s) (D.dated e j b (s + 1)) 0
      ((D.price e j b).price s) (by rw [add_zero, add_mul]; exact h.1)
    simpa only [Nat.cast_zero, zero_div, add_zero, spot, fee] using le
  have hdir : D.spot e j b s ≤ D.fee e j b s * D.alpha e j b s 0 := direct_units _ _ _ h.2.1
  have hoth : D.spot e j b (s + 1) ≤ D.fee e j b s * D.alpha e j b s 1 := direct_units _ _ _ h.2.2
  exact before_menu w j s lo TK (T s) _ _ _ (density_nn w j T _ (D.ten_nn e j b) s)
    (D.fee_nn e j b s) htot (by rw [hd]; exact hdir) (by rw [ho]; exact hoth)

theorem late_physical (T : ℕ → Terms) (w : Path) (e j : ℕ) (b : Bool) (s : ℕ)
    (lo : j < s) (late : 36 ≤ s) (hi : s < 44) (h : D.lateCheck e j b s = true) :
    pointMenu w j s TK (T s) (D.spot e j b)
      (density w j T (D.tenPrices e j b) s) (D.fee e j b s) := by
  simp only [lateCheck, decide_eq_true_eq] at h
  let r := D.latePeak e j b s
  have pos : 0 < r := h.1
  have small : r ≤ 65536 := h.2.1
  have pr : 0 < (r : ℚ) / 65536 := div_pos (Nat.cast_pos.mpr pos) (by norm_num)
  have le : (r : ℚ) / 65536 ≤ 1 := by
    rw [div_le_iff₀ (by norm_num), one_mul]
    exact_mod_cast small
  refine unrestricted w j s TK (T s) _ _ _ (D.spot_nn e j b)
    (density_nn w j T _ (D.ten_nn e j b) s) (D.fee_nn e j b s)
    (density_late w j T _ s late) ?_
  refine (late_total w j s lo late TK (T s) _ (D.spot_nn e j b) _ pr le ?_).trans ?_
  · intro A ha y hy
    have date := (complete_inside ha hy).1
    have cap : D.dated e j b (s + 2 + y.1) ≤ r :=
      D.firstWindow_le e j b (s + 1) (44 - s) _ (by omega) (by omega)
    unfold spot
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr cap) (by norm_num)
  have bill := Contacts.EndTree.fee_le (2 ^ 88) 65536 (44 - s) r (by decide) (by decide) pos
  push_cast at bill
  exact (add_le_add_right bill _).trans (menu_units _ _ _ _ h.2.2)

theorem physical_menu (k : Fin 3) (q z u d : ℕ) (w : Path) (e j : ℕ) (b : Bool)
    (side : D.sideCheck e j b = true)
    (mid : ∀ s, j < s → s < 36 → D.Selection q z u d e j b s)
    (hj : j < 36) (s : ℕ) (ne : s ≠ j) (hi : s < 44) :
    let T := Refresh.termList TK q z u d
    pointMenu w j s TK (T s) (D.spot e j b)
      (density w j T (D.tenPrices e j b) s) (((D.price e j b).rates k).price s) := by
  have h := D.side_spec side
  by_cases early : s < j
  · exact D.before_physical _ w e j b s early (by omega) (h.2.1 s early)
  have lo : j < s := by omega
  by_cases first : s < 36
  · exact D.middle_physical q z u d w e j b s lo first (mid s lo first)
  exact D.late_physical _ w e j b s lo (by omega) hi (h.2.2 s (by omega) hi)

/-! ### Transport wiring -/

def wireRow (e j : ℕ) (b : Bool) (t l f n : ℕ) : List ℕ :=
  (List.range 10).map fun i =>
    if wireActive j t l f n then D.donor e j b (t - n) i else 0

def wireRows (e j : ℕ) (b : Bool) (t l f : ℕ) : List (List ℕ) :=
  (List.range 11).map fun i => D.wireRow e j b t l f (9 + i)

def wireCost (e j : ℕ) (b : Bool) (t l f : ℕ) (g : Bool) : ℕ :=
  Uniform2752InteriorBandTransport.transport g (D.wireRows e j b t l f)

theorem wire_at (e j : ℕ) (b : Bool) (t l f i : ℕ) (hi : i < 11) :
    (D.wireRows e j b t l f).getD i [] = D.wireRow e j b t l f (9 + i) := by
  simp [wireRows, List.getD, List.getElem?_map, List.getElem?_range hi]

theorem wire_full (e j : ℕ) (b : Bool) (t l f : ℕ) : fullRows (D.wireRows e j b t l f) := by
  intro i hi
  rw [D.wire_at e j b t l f i hi]
  simp [wireRow]

theorem wire_value (e j : ℕ) (b : Bool) (t l f n : ℕ) (lo : 9 ≤ n) (hi : n < 20) (i : Fin 10) :
    pricesAt (D.wireRows e j b t l f) (2 ^ 25) n i =
      if wireActive j t l f n then (D.donor e j b (t - n) i.val : ℚ) / 2 ^ 25 else 0 := by
  rw [pricesAt, D.wire_at e j b t l f (n - 9) (by omega), Nat.add_sub_of_le lo, vector, wireRow]
  rw [List.getD, List.getElem?_map, List.getElem?_range i.isLt]
  by_cases ha : wireActive j t l f n <;> norm_num [ha]

theorem wire_bound (w : Path) (v : Interval) (g : Bool) (dest : Reads.target w v g)
    (lo : 9 ≤ v.start) (e j : ℕ) (b : Bool) (l f : ℕ) :
    (∑ n ∈ lags g, gross (pricesAt (D.wireRows e j b v.start l f) (2 ^ 25) n)
      g n ((wireTarget w).relative v.start v.src n)) ≤
      (D.wireCost e j b v.start l f g : ℚ) / 2 ^ 25 := by
  let rs := D.wireRows e j b v.start l f
  have bounds := bounds_of_rows (D.wire_full e j b v.start l f) g (2 ^ 25)
  have off : ∀ n ∈ Ico 10 14, v.start < n → ∀ i, pricesAt rs (2 ^ 25) n i = 0 := by
    intro n hn lt i
    obtain ⟨a, c⟩ := mem_Ico.mp hn
    rw [D.wire_value e j b v.start l f n (by omega) (by omega)]
    exact if_neg fun h => lt.not_ge h.1
  obtain ⟨code, pair, eq⟩ := wire_path w v g _ off
  have hit := bounds.short _ (wire_start w v g dest lo) code pair
  have total := transport_eq rs g (2 ^ 25)
  push_cast at total
  refine (path_bound _ _ _ _ _ (eq.le.trans hit) ?_).trans total.le
  intro n hn
  exact bounds.long n hn _ (Int.emod_nonneg _ (by decide))
    (by unfold Contacts.Sieve.Columns.Target.relative; omega)

theorem wire_total (w : Path) (e j : ℕ) (b : Bool) (l f : ℕ) (T : ℕ → Terms)
    (v : Interval) (g : Bool) (dest : Reads.target w v g) :
    (∑ s ∈ paying j l f g v, offer (menuDomain w j T)
      (density w j T (D.tenPrices e j b)) v s) ≤
      (D.wireCost e j b v.start l f g : ℚ) / 2 ^ 25 := by
  by_cases lo : 9 ≤ v.start
  · let S := paying j l f g v
    let n := fun s => v.start - s
    have sub : S.image n ⊆ lags g := by
      intro k hk
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hk
      exact (paying_info hs).2.1
    refine le_trans ?_ (D.wire_bound w v g dest lo e j b l f)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
      (fun k _ _ => gross_nonneg _ (fun i => div_nonneg (Nat.cast_nonneg _) (by positivity)) _ _ _))
    rw [sum_image (paying_injective j l f g v)]
    refine sum_le_sum fun s hs => ?_
    have hp : pricesAt (D.wireRows e j b v.start l f) (2 ^ 25) (v.start - s) = D.tenPrices e j b s := by
      obtain ⟨le, lag, ok⟩ := paying_info hs
      obtain ⟨lo', hi'⟩ := mem_Ico.mp lag
      funext i
      rw [D.wire_value _ _ _ _ _ _ _ (by split at lo' <;> omega) hi', if_pos ok, Nat.sub_sub_self le]
      rfl
    rw [hp]
    exact offer_bound w j T (D.tenPrices e j b) v s g (mem_range.mp (mem_filter.mp hs).1)
      (mem_filter.mp hs).2.2.2 (D.ten_nn e j b s)
  have empty : paying j l f g v = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun s hs => ?_
    have h := (mem_Ico.mp (paying_info hs).2.1).1
    split at h <;> omega
  rw [empty, sum_empty]
  exact div_nonneg (Nat.cast_nonneg _) (by norm_num)

def wireBill (k : Fin 3) (q e j : ℕ) (b : Bool) (s l f : ℕ) (g : Bool) : ℚ :=
  Retained.Local.basicPrice (Event.width k) q s +
    (Retained.Local.exitPrice (Event.width k) e s g : ℚ) +
    nearReserve b j g s + rootRate b j g s + (D.wireCost e j b s l f g : ℚ) / 2 ^ 25

structure TransportSpec (k : Fin 3) (q e j : ℕ) (b : Bool) : Prop where
  ordinary : ∀ s, 7 - k.val ≤ s → s ≤ 45 →
    D.wireBill k q e j b s (s / 4) 7 false ≤ (D.dated e j b s : ℚ) / 32
  arrival : ∀ s, 7 - k.val ≤ s → s < 44 → ∀ i : Fin 4,
    D.wireBill k q e j b s (s / 4) (2 * i.val + 1) false ≤ ((D.price e j b).arrive i s : ℚ) / 32
  guard : ∀ up : Bool, D.wireBill k q e j b 44 11 (if up then 7 else 3) true ≤
    ((D.price e j b).guard up : ℚ)

def frontCheck (k : Fin 3) (q e j : ℕ) (b : Bool) : Prop :=
  ∀ i : Fin 7, (upperRef q (D.firstRate e j b) (6 - k.val - j) b (FirstBooks.K q)).getD i.val 0 ≤
    (D.price e j b).front i

theorem initial_limitK {N : Type} [Fintype N] [Subsingleton N] {date : N → ℕ}
    {b : Bool} {j : ℕ} (k : Fin 3) (q : ℕ) (ok : validDates date b j)
    (e : ℕ) (v : Interval) (g : Bool) :
    initialCost k q e date v g ≤
      Retained.Local.basicPrice (Event.width k) q v.start +
        (Retained.Local.exitPrice (Event.width k) e v.start g : ℚ) +
        nearReserve b j g v.start := by
  unfold initialCost
  apply add_le_add_right
  cases isEmpty_or_nonempty N with
  | inl empty =>
    rw [Fintype.sum_empty]
    exact near_nn ..
  | inr nonempty =>
    obtain ⟨n⟩ := nonempty
    rw [sum_eq_single n (fun m _ ne => (ne (Subsingleton.elim m n)).elim)
      (fun h => (h (mem_univ _)).elim)]
    exact immediate_limit (ok n).1 (ok n).2 g v.start

/-! ### Physical cap assembly for any `(k, q)` -/

theorem physical_of_tables (k : Fin 3) (q z u d : ℕ) (lo : 29 ≤ q) (hiq : q ≤ 45)
    (e j : ℕ) (b : Bool) (hj : j < 36)
    (side : D.sideCheck e j b = true)
    (front : D.frontCheck k q e j b)
    (mid : ∀ s, j < s → s < 36 → D.Selection q z u d e j b s)
    (transport : D.TransportSpec k q e j b) :
    (Retained.Concrete.spec (D.price e j b) (firstPlan q (D.firstRate e j b))
      TK z u d).physicalCap k e j b := by
  let p := D.price e j b
  let R := D.firstRate e j b
  let P := firstPlan q R
  let T := Refresh.termList TK q z u d
  refine Retained.Concrete.physical_of_priced p P TK z u d k e j b hj ?_
  intro t ht S _ h δ r
  let L := FirstCover.routes.filter fun xs => FirstCover.triple xs = b
  have en : ∀ xs ∈ L, Enumerated xs :=
    fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2
  have branch : ∀ xs ∈ L, xs ∈ triples ↔ b = true := by
    intro xs hx
    rw [← (mem_filter.mp hx).2, FirstCover.triple, decide_eq_true_eq]
  have hunit : (p.rates k).price j = 1 := by
    change (p.price j : ℚ) / 2 ^ 88 = 1
    rw [(D.side_spec side).1]; norm_num
  have hfront (i : Fin 7) :
      ((upperRef q R (6 - k.val - j) b (FirstBooks.K q)).getD i.val 0 : ℚ) / SCALE ≤
        (p.front i : ℚ) / 2 ^ 224 := by
    have den : (SCALE : ℚ) = 2 ^ 224 := by norm_num [SCALE]
    rw [den]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (front i)) (by norm_num)
  have hacc : ∀ {N : Type} [Fintype N] [DecidableEq N] [Subsingleton N]
      (c : Change) (x : p.History k t c) (date : N → ℕ) (M : Fin 11 → Miss)
      (deg : ℕ) (β frontQ H : ℚ),
      passing j t M → room q t → ready r x →
      0 ≤ β → 0 ≤ H →
      β * H * (1 / 2 : ℚ) ^ Fintype.card (Fixed c) * (1 / 2 : ℚ) ^ Fintype.card N = frontQ →
      deg < 7 →
      ((upperRef q R (6 - k.val - j) b (FirstBooks.K q)).getD deg 0 : ℚ) / SCALE ≤ H →
      validDates date b j →
      Nonempty (Account P p k j t δ r M c x date e TK T L deg β frontQ) := by
    intro N _ _ _ c x date M deg β frontQ H ok fit active pos hf share hdeg htab valid
    let w := Event.path k r
    let weights := density w j T (D.tenPrices e j b)
    have hres : ∀ (z0 : Board t c (Markers (bundles P L deg)) (Keys (pool w (paidDates j M c) j T)) N h),
        (locations x (marked w j) (pointOf (B := pool w (paidDates j M c) j T)) (guardSource w δ) date r z0).continued = false →
        (locations x (marked w j) (pointOf (B := pool w (paidDates j M c) j T)) (guardSource w δ) date r z0).start ≤ 45 →
        (guarded z0 = true → (locations x (marked w j) (pointOf (B := pool w (paidDates j M c) j T)) (guardSource w δ) date r z0).start = 44) →
        ∀ l f, (∀ s ∈ paidDates j M c, s ≤ 35 → included j l f s) →
        ∀ limit, D.wireBill k q e j b
          (locations x (marked w j) (pointOf (B := pool w (paidDates j M c) j T)) (guardSource w δ) date r z0).start
          l f (guarded z0) ≤ limit →
        coversRate k q p j t δ r M c x date e T L deg b R weights z0 limit := by
      intro z0 fresh stop guard l f rows limit bill
      have dest := board_target r x j (paidDates j M c) T δ date en z0 fresh
      have paid_bound := paid_sum w j l f (guarded z0) M (menuDomain w j T) weights
        (density_nn w j T _ (D.ten_nn e j b)) (density_support w j T _) (density_rooted w j T _)
        _ (fun _ => rfl) z0 fresh dest stop guard rows
      have tr := D.wire_total w e j b l f T _ (guarded z0) dest
      refine ⟨_, paid_bound.trans (div_le_div_of_nonneg_right tr
        (by unfold Retained.Prefix.scale; positivity)), ?_⟩
      exact (add_le_add (add_le_add (initial_limitK k q valid e _ (guarded z0)) le_rfl) le_rfl).trans bill
    refine funded_account k p j t δ r M c x date e TK T L deg b R weights lo hiq β frontQ H
      pos hf share en branch hdeg htab (density_nn w j T _ (D.ten_nn e j b)) ?_ ?_ ?_
      (reserve_decline k q p j t δ r M c x date e T L deg b R weights)
      (D.spot e j b) (D.spot_nn e j b) ?_ ?_
    · intro z0 live
      refine reserve_mark k q p j t δ r M c x date e T L deg b R weights z0 live ?_
      obtain ⟨hlo, hhi⟩ := marker_range w j R L deg b branch z0
      refine hres (mark z0) rfl (by change (marked w j z0).start ≤ 45; split at hhi <;> omega)
        (by intro h; cases h) ((marked w j z0).start / 4) 7
        (fun s _ hs => included_all j _ s hs) R ?_
      have hord := transport.ordinary (marked w j z0).start (live.2 z0.slot)
        (by split at hhi <;> omega)
      have hdl := D.dated_le e j b (marked w j z0).start hlo (by split at hhi <;> omega)
      exact hord.trans (by
        have : (D.dated e j b (marked w j z0).start : ℚ) / 32 ≤ (R : ℚ) := by
          have : (D.dated e j b (marked w j z0).start : ℚ) ≤ R := Nat.cast_le.mpr hdl
          linarith
        exact this)
    · intro i
      refine reserve_guard k q p j t δ r M c x date e T L deg b R weights i ?_
      refine hres (sink (.inl i)) rfl (by change 44 ≤ 45; decide) (fun _ => rfl) 11
        (if 4 ≤ (t.state (Fin.last 11)).2.val then 7 else 3)
        (fun _ hs le => included_guard ok hs le) _ ?_
      have hg := transport.guard (decide (4 ≤ (t.state (Fin.last 11)).2.val))
      simp only [decide_eq_true_eq] at hg
      exact hg
    · refine reserve_run k q p j t δ r M c x date e T L deg b R weights fit ?_
      intro u0
      obtain ⟨hlo, hhi⟩ := p.extra_time k t r c x u0
      refine hres (sink (.inr (.inl (.inr (.inl u0))))) rfl
        (by change (p.extraPoint k t r c x u0).start ≤ 45; omega)
        (by intro h; cases h) u0.1.val (2 * ((t.state u0.1.castSucc).2.val / 2) + 1)
        (fun _ hs le => included_arrival ok hs le u0.1) _ ?_
      let s0 := (p.extraPoint k t r c x u0).start
      have hblock : s0 / 4 = u0.1.val := by omega
      have htop : s0 < 44 := by omega
      have ha := transport.arrival s0 (active u0) htop (group (t.state u0.1.castSucc).2)
      rw [hblock] at ha
      refine ha.trans ?_
      let idx : Fin 4 := ⟨s0 - 4 * u0.1.val, by omega⟩
      have hslot : Front.slot u0.1 idx = s0 := by change 4 * u0.1.val + (s0 - 4 * u0.1.val) = s0; omega
      have hple := p.price_le u0.1 (t.state u0.1.castSucc).2 idx
      rw [hslot] at hple
      change (p.arrive (group (t.state u0.1.castSucc).2) s0 : ℚ) / 32 ≤
        (p.blockPrice u0.1 (t.state u0.1.castSucc).2 : ℚ)
      rw [div_le_iff₀ (by norm_num), mul_comm]
      exact_mod_cast hple
    · intro i hlo
      have bound := reserve_paid k q p j t δ r M c x date e T L deg b R weights i
        ((D.dated e j b i.val.1 : ℚ) / 32) ?_
      · exact bound.trans_eq (by unfold spot; ring)
      · refine hres (paid i) rfl (paid_range w j M c T i) (by intro h; cases h)
          (i.val.1 / 4) 7 (fun s _ hs => included_all j _ s hs) _ ?_
        exact transport.ordinary i.val.1 hlo (paid_range w j M c T i)
    · intro s hs
      obtain ⟨mem, ne, _⟩ := mem_filter.mp (mem_filter.mp hs).1
      exact D.physical_menu k q z u d w e j b side mid hj s ne (mem_range.mp mem)
  constructor
  · apply Tariff.normal_price P p k j t S TK T δ L r 0 e hj ht en
    apply Tariff.Board.zero_account P p k j t S TK T δ L r 0 e en hunit
    intro x M ok fit active _
    exact hacc .normal x (fun n : Empty => n.elim) M 0 1 p.initial.zero p.initial.zero
      ok fit active zero_le_one p.initial.zero0 (by rw [fixed_card]; simp)
      (by decide) (hfront 0) (fun n => n.elim)
  · intro a exit
    apply Tariff.exit_price P p k j t S TK T δ L r 0 e hj ht en a exit
    apply Tariff.Board.near_account P p k j t S TK T δ L r 0 e en hunit hj a exit
    intro x M ok fit active hit
    refine hacc (nearChange (Event.path k r) j a exit) x
      (fun _ : Declines (Event.path k r) j a exit => j + 1 + a.val) M (a.val + 1)
      (shareRate k j r a) (p.initial.mass a / 2) (p.initial.mass a)
      ok fit active (by unfold shareRate; split <;> norm_num) (p.initial.mass0 a)
      (exit_budget k j r a exit _) (by omega) (hfront a.succ) ?_
    intro _
    change j + 1 ≤ j + 1 + a.val ∧ j + 1 + a.val ≤ j + (if b then 2 else 6)
    cases b
    · simp only [Bool.false_eq_true, if_false]; omega
    · have small := triple_age en (fun xs hx => (branch xs hx).mpr rfl) a hit
      simp only [if_true]; omega

/-! ### Full `Tables` bundle and row-bound theorems for any `(k, q)` -/

structure Tables (k : Fin 3) (q z u d : ℕ) (early mid : List Retained.Compact.Item) : Prop where
  wave_valid : Wave.valid q z
  cyclic_book : Wave.Cyclic.Book q z u d
  words : ∀ s, s < 36 → Sieve.Later.Words.complete TK q ((Wave.coverage q z u d).getD s 0) = true
  side : ∀ e ∈ MiddleBand.endpoints false (fourth k q), ∀ j < 36, ∀ b,
    FirstCover.supported k j b → D.sideCheck e j b = true
  front : ∀ e ∈ MiddleBand.endpoints false (fourth k q), ∀ j < 36, ∀ b,
    FirstCover.supported k j b → D.frontCheck k q e j b
  middle : ∀ e ∈ MiddleBand.endpoints false (fourth k q), ∀ j < 36, ∀ b,
    FirstCover.supported k j b → ∀ s, j < s → s < 36 → D.Selection q z u d e j b s
  transport : ∀ e ∈ MiddleBand.endpoints false (fourth k q), ∀ j < 36, ∀ b,
    FirstCover.supported k j b → D.TransportSpec k q e j b
  budget_early : ∀ e ∈ MiddleBand.endpoints false (fourth k q), ∀ j < 26, ∀ b,
    FirstCover.supported k j b →
    Valid8 (D.rates e j b) ∧
    sharedQuoteK k q (D.rates e j b) j true e ≤ Retained.Compact.units e j b early +
      if e = 1 then 0 else sharedQuoteK k q (D.rates e j b) j false (MiddleBand.past (fourth k q) e)
  budget_middle : ∀ e ∈ MiddleBand.endpoints false (fourth k q), ∀ j, 26 ≤ j → j < 36 → ∀ b,
    FirstCover.supported k j b →
    Valid8 (D.rates e j b) ∧
    sharedQuoteK k q (D.rates e j b) j true e ≤ Retained.Compact.units e j b mid +
      if e = 1 then 0 else sharedQuoteK k q (D.rates e j b) j false (MiddleBand.past (fourth k q) e)
  early_cap : W k q * ((Retained.Compact.total early : ℚ) / Retained.Compact.denom k q +
    spillS (Event.width k) q) ≤ firstPrice k q
  middle_cap : W k q * ((Retained.Compact.total mid : ℚ) / Retained.Compact.denom k q) ≤
    midPrice k q

private theorem weight_positive : 0 < TK.weight := by decide +kernel

theorem first_bound_of_tables {k : Fin 3} {q z u d : ℕ} {early mid : List Retained.Compact.Item}
    (lo : 29 ≤ q) (hiq : q ≤ 45) (h : D.Tables k q z u d early mid) :
    W k q * ((∑ j ∈ range 26, prob q (fun a r =>
      deepAt j k q a r ∧ MiddleBand.allowed (MiddleBand.physical k q) a r)) +
        spillS (Event.width k) q) ≤ firstPrice k q := by
  have hq : FirstCover.Quoted k q (range 26) D.firstRate (Retained.Compact.amount k q early) := by
    refine Retained.Concrete.clipped_quote h.wave_valid h.cyclic_book weight_positive
      D.firstRate (Retained.Compact.amount k q early) D.price
      (fun _ hj => (mem_range.mp hj).trans (by decide))
      (fun _ _ s hs _ => h.words s hs) ?_ ?_
    · intro e he j hj b hb
      have hlt : j < 36 := (mem_range.mp hj).trans (by decide)
      exact D.physical_of_tables k q z u d lo hiq e j b hlt
        (h.side e he j hlt b hb) (h.front e he j hlt b hb)
        (h.middle e he j hlt b hb) (h.transport e he j hlt b hb)
    · intro e he j hj b hb
      have h26 : j < 26 := mem_range.mp hj
      obtain ⟨hv, hok⟩ := h.budget_early e he j h26 b hb
      exact price_boundK k q hiq (D.rates e j b) j e (h26.trans (by decide)) hv _ hok
  exact FirstCover.first_row lo hiq hq
    ((Retained.Compact.weighted k q early (range 26) _).trans h.early_cap)

theorem middle_bound_of_tables {k : Fin 3} {q z u d : ℕ} {early mid : List Retained.Compact.Item}
    (lo : 29 ≤ q) (hiq : q ≤ 45) (h : D.Tables k q z u d early mid) :
    W k q * (∑ j ∈ Ico 26 36, prob q (fun a r =>
      deepAt j k q a r ∧ MiddleBand.allowed (MiddleBand.physical k q) a r)) ≤ midPrice k q := by
  have hq : FirstCover.Quoted k q (Ico 26 36) D.firstRate (Retained.Compact.amount k q mid) := by
    refine Retained.Concrete.clipped_quote h.wave_valid h.cyclic_book weight_positive
      D.firstRate (Retained.Compact.amount k q mid) D.price
      (fun _ hj => (mem_Ico.mp hj).2)
      (fun _ _ s hs _ => h.words s hs) ?_ ?_
    · intro e he j hj b hb
      have hlt := (mem_Ico.mp hj).2
      exact D.physical_of_tables k q z u d lo hiq e j b hlt
        (h.side e he j hlt b hb) (h.front e he j hlt b hb)
        (h.middle e he j hlt b hb) (h.transport e he j hlt b hb)
    · intro e he j hj b hb
      obtain ⟨h26, h36⟩ := mem_Ico.mp hj
      obtain ⟨hv, hok⟩ := h.budget_middle e he j h26 h36 b hb
      exact price_boundK k q hiq (D.rates e j b) j e h36 hv _ hok
  have hbud : W k q * FirstCover.bill k q (Ico 26 36) (Retained.Compact.amount k q mid) ≤ midPrice k q := by
    rw [← add_zero (FirstCover.bill _ _ _ _)]
    have hw := Retained.Compact.weighted k q mid (Ico 26 36) 0
    rw [add_zero] at hw
    exact hw.trans h.middle_cap
  exact FirstCover.middle_row lo hiq hq hbud

#print axioms first_bound_of_tables
#print axioms middle_bound_of_tables
end CellData
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b
