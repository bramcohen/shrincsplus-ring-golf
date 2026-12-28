import Uniform2754IncompleteD1CellCheckHat

/-! The D1 invoice at any cell table and any cap.

`direct`, `paidBills`, `invoice`, `checkedInvoice` and `checkedInvoiceHat` bound
`totalCost gapRows` by `50813/100`, through 2,754's cell targets `Uniform2754.D1.cells` and their
per-load allowance. Here the targets are a parameter `T : Targets` and the cap a parameter `G`,
with the single premise `(∑ T)/10^8 ≤ G` (`Capped`). The proofs are those of the fixed versions,
with `totalAt` in place of `totalCells`:

* `directAt`, `paidBillsAt`, `invoiceAt` (with `CoveredAt`, `emptyCoveredAt`);
* `CellCheckHatAt` (the cell check with `fits` against `T i j k`), `CellCheckHatAt.cover`, and
  `checkedInvoiceHatAt : totalCost gapRows ≤ G`.

The consumers already take the gap bound as a premise with a free cap: `ReceiptCut.gap`,
`screened_physical` and `prices_physical` (`gap : totalCost gapRows ≤ G`), so a 2,752 schedule
names its own table and `G` and feeds `checkedInvoiceHatAt` there. The fixed versions are the case
`T = Uniform2754.D1.cells`, `G = 50813/100` (`cells_capped`, `ofHat`). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

/-- Integer cell targets in units of `10^-8` μG. -/
abbrev Targets := Fin 28 → Fin 44 → Fin 3 → ℕ

/-- The cap premise: the targets sum to at most `G` μG. -/
def Capped (T : Targets) (G : ℚ) : Prop := ((∑ i, ∑ j, ∑ k, T i j k : ℕ) : ℚ) / 10^8 ≤ G

theorem totalAt (T : Targets) {G : ℚ} (cap : Capped T G)
    (charge : Fin 28 → Fin 44 → Fin 3 → ℚ)
    (check : ∀ i j k, charge i j k * 10^6 ≤ (T i j k : ℚ) / 10^8) :
    (∑ i, (∑ j, ∑ k, charge i j k) * 10^6) ≤ G := by
  calc (∑ i, (∑ j, ∑ k, charge i j k) * 10^6) = ∑ i, ∑ j, ∑ k, charge i j k * 10^6 := by
        simp only [sum_mul]
    _ ≤ ∑ i, ∑ j, ∑ k, (T i j k : ℚ) / 10^8 :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => check i j k
    _ = ((∑ i, ∑ j, ∑ k, T i j k : ℕ) : ℚ) / 10^8 := by
        push_cast
        simp only [sum_div]
    _ ≤ G := cap

/-- 2,754's targets fit the 2,754 cap. -/
theorem cells_capped : Capped _root_.Uniform2754.D1.cells (50813 / 100) := by
  unfold Capped
  have f := _root_.Uniform2754.D1.fits
  have s : (∑ i, ∑ j, ∑ k, _root_.Uniform2754.D1.cells i j k) ≤ 50759109631 := by
    rw [← _root_.Uniform2754.D1.allowanceSum]
    exact sum_le_sum fun i _ => f i
  have s' : ((∑ i, ∑ j, ∑ k, _root_.Uniform2754.D1.cells i j k : ℕ) : ℚ) ≤ 50759109631 := by
    exact_mod_cast s
  rw [div_le_iff₀ (by norm_num)]
  linarith

def WithinAt (T : Targets) (p : Plans) : Prop :=
  ∀ (i : Fin 28) (j : Fin 44) (k : Fin 3), inRange j → 4 ≤ i.val+1 →
    Load.commonPrice k i * incompleteQuote (rows p) j k i * 10^6 ≤ (T i j k : ℚ) / 10^8

theorem directAt (T : Targets) {G : ℚ} (cap : Capped T G) (p : Plans) (check : WithinAt T p) :
    totalCost gapRows ≤ G := by
  apply budget (exactPaid p)
  refine totalAt T cap
    (fun i j k => Load.commonPrice k i * served (incompleteQuote (rows p)) j k i) ?_
  intro i j k
  unfold served
  split
  · rename_i h
    exact check i j k h.1 h.2
  rw [mul_zero, zero_mul]
  positivity

theorem paidBillsAt (T : Targets) {G : ℚ} (cap : Capped T G) (p : Bills)
    (check : ∀ (i : Fin 28) (j : Fin 44) (k : Fin 3), inRange j → 4 ≤ i.val+1 →
      weighted p i j k ≤ (T i j k : ℚ) / 10^8) :
    totalCost gapRows ≤ G := by
  apply directAt T cap (fun j k i => (p j k i).plan)
  intro i j k rangeJ lo
  refine le_trans ?_ (check i j k rangeJ lo)
  unfold weighted incompleteQuote
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by unfold Load.commonPrice Load.common; positivity)
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  have le : (2 * ∑ s ∈ range (gapLimit (i.val+1) (j.val+1+11)),
      ((p j k i).plan.row (moments j k i)).atLength (i.val+1) (s+1) : ℚ≥0) ≤
      2 * ∑ s ∈ range (gapLimit (i.val+1) (j.val+1+11)),
        (p j k i).atLength (moments j k i) (s+1) := by
    apply mul_le_mul_of_nonneg_left _ zero_le
    exact sum_le_sum fun s _ => (p j k i).bound _ lo i.isLt (Nat.succ_pos _)
      (Nat.succ_le_succ rangeJ.2) _
  exact NNRat.cast_le.mpr le

def CoveredAt (T : Targets) (book : hasPrices) (i : Fin 28) (j : Fin 44) (k : Fin 3) :=
  ∃ a : Schedule, cellCost book a i j k ≤ (T i j k : ℚ) / 10^8

theorem invoiceAt (T : Targets) {G : ℚ} (cap : Capped T G) (book : hasPrices)
    (ok : ∀ (i : Fin 28) (j : Fin 44) (k : Fin 3), inRange j → 4 ≤ i.val+1 →
      CoveredAt T book i j k) : totalCost gapRows ≤ G := by
  let fallback : Schedule :=
    ⟨fun _ => false,fun _ _ _ => 0,fun _ => 0,fun _ => 1,fun _ => 1,fun _ _ => 1⟩
  let a := fun (i : Fin 28) (j : Fin 44) (k : Fin 3) =>
    if h : inRange j ∧ 4 ≤ i.val+1 then (ok i j k h.1 h.2).choose else fallback
  apply paidBillsAt T cap (fun j k i => atCell book (a i j k) i j k)
  intro i j k hj hi
  change cellCost book (a i j k) i j k ≤ _
  unfold a
  rw [dif_pos (And.intro hj hi)]
  exact (ok i j k hj hi).choose_spec

theorem emptyCoveredAt (T : Targets) (book : hasPrices) {i : Fin 28} {j : Fin 44} {k : Fin 3}
    (h : emptyRow i j k) : CoveredAt T book i j k := by
  let a : Schedule :=
    ⟨fun _ => false,fun _ _ _ => 0,fun _ => 0,fun _ => 1,fun _ => 1,fun _ _ => 1⟩
  refine ⟨a,?_⟩
  have zero : ∑ s ∈ range (gapLimit (i.val+1) (j.val+1+11)),
      (atCell book a i j k).atLength (moments j k i) (s+1) = 0 := by
    apply sum_eq_zero
    intro s hs
    have lt := mem_range.mp hs
    exact noTravel book a _ _ _ _ _ i.isLt (lt.trans_le h.1)
      (h.2 ⟨s,lt.trans_le h.1⟩ lt)
  rw [cellCost,zero,mul_zero,NNRat.cast_zero,mul_zero,mul_zero,zero_mul]
  positivity

/-- The cell check of `CellCheckHat` against the target `T i j k`. -/
structure CellCheckHatAt (Mhat : Fin 44 → Fin 3 → Fin 28 → ℕ → ℚ≥0) (T : Targets)
    (i : Fin 28) (j : Fin 44) (k : Fin 3) where
  schedule : Schedule
  pick : ℕ → ℕ → ℕ
  marker : ℕ → ℕ → ℚ≥0
  areaDot : ℕ → ℚ≥0
  momentsWord : ℕ
  termsWord : ℕ
  areaWord : ℕ
  fit : Fits schedule pick (i.val+1) (j.val+1) (Layout.minAge k (j.val+1))
  forest : _root_.Uniform2754.D1.Packed.Inputs (Mhat j k i) (multiplier i k * 2^192) (i.val+1)
    (fun c => byCountHat schedule pick (Mhat j k i) marker (i.val+1) (j.val+1)
      (Layout.minAge k (j.val+1)) c * 2^252)
    i.val momentsWord termsWord
  area : areaTotalHat schedule (Mhat j k i) areaDot (i.val+1) (j.val+1) (Layout.minAge k (j.val+1)) *
    multiplier i k * 2^444 ≤ areaWord
  fits : (_root_.Uniform2754.D1.Packed.loop i.val momentsWord termsWord _root_.Uniform2754.D1.Packed.zero + areaWord) *
    10^8 ≤ T i j k * 2^444

def CellCheckHatAt.Sound {Mhat : Fin 44 → Fin 3 → Fin 28 → ℕ → ℚ≥0} {T : Targets} {i : Fin 28}
    {j : Fin 44} {k : Fin 3} (x : CellCheckHatAt Mhat T i j k) : Prop :=
  MarkerWords x.schedule x.marker (i.val+1) (j.val+1) (Layout.minAge k (j.val+1)) ∧
    AreaWords x.schedule x.areaDot (i.val+1) (j.val+1) (Layout.minAge k (j.val+1))

theorem unscaleAt (i : Fin 28) (k : Fin 3) (z : ℚ≥0) (n : ℕ)
    (le : z * multiplier i k ≤ (n:ℚ≥0)/10^8) :
    Load.commonPrice k i * (Load.unitCap k * ((2*z:ℚ≥0):ℚ)) * 10^6 ≤ (n:ℚ)/10^8 := by
  have b := NNRat.coe_le_coe.mpr le
  push_cast at b ⊢
  refine le_trans (le_of_eq ?_) b
  change _ = (z:ℚ) * (Load.commonPrice k i * (Load.unitCap k * 2) * 10^6)
  ring

theorem CellCheckHatAt.cover {Mhat : Fin 44 → Fin 3 → Fin 28 → ℕ → ℚ≥0} {T : Targets}
    (dom : ∀ j k i d, moments j k i d ≤ Mhat j k i d)
    (book : hasPrices) {i : Fin 28} {j : Fin 44} {k : Fin 3}
    (x : CellCheckHatAt Mhat T i j k) (sound : x.Sound) : CoveredAt T book i j k := by
  refine ⟨x.schedule,?_⟩
  have bound := fitsHat x.schedule book (moments j k i) i.isLt (Nat.succ_pos _)
    (dom j k i) x.fit sound.1 sound.2 (multiplier i k) x.forest x.area x.fits
  exact unscaleAt i k _ _ bound

/-- The D1 invoice at targets `T` and cap `G`. -/
theorem checkedInvoiceHatAt {Mhat : Fin 44 → Fin 3 → Fin 28 → ℕ → ℚ≥0} (T : Targets) {G : ℚ}
    (cap : Capped T G)
    (dom : ∀ j k i d, moments j k i d ≤ Mhat j k i d) (book : hasPrices)
    (input : ∀ (i : Fin 28) (j : Fin 44) (k : Fin 3), inRange j → 4 ≤ i.val+1 →
      (i,j,k) ∉ emptyCases → ∃ x : CellCheckHatAt Mhat T i j k, x.Sound) :
    totalCost gapRows ≤ G := by
  apply invoiceAt T cap book
  intro i j k active lo
  by_cases h : (i,j,k) ∈ emptyCases
  · exact emptyCoveredAt T book (casesChecked (i,j,k) h)
  obtain ⟨x, sound⟩ := input i j k active lo h
  exact x.cover dom book sound

/-- A fixed-table check is a check at `T = cells`. -/
def ofHat {Mhat : Fin 44 → Fin 3 → Fin 28 → ℕ → ℚ≥0} {i : Fin 28} {j : Fin 44} {k : Fin 3}
    (x : CellCheckHat Mhat i j k) : CellCheckHatAt Mhat _root_.Uniform2754.D1.cells i j k :=
  ⟨x.schedule, x.pick, x.marker, x.areaDot, x.momentsWord, x.termsWord, x.areaWord, x.fit,
    x.forest, x.area, x.fits⟩

/-- `checkedInvoiceHat` recovered from the parametric form. -/
theorem checkedInvoiceHat' {Mhat : Fin 44 → Fin 3 → Fin 28 → ℕ → ℚ≥0}
    (dom : ∀ j k i d, moments j k i d ≤ Mhat j k i d) (book : hasPrices)
    (input : ∀ (i : Fin 28) (j : Fin 44) (k : Fin 3), inRange j → 4 ≤ i.val+1 →
      (i,j,k) ∉ emptyCases → ∃ x : CellCheckHat Mhat i j k, x.Sound) :
    totalCost gapRows ≤ 50813 / 100 :=
  checkedInvoiceHatAt _ cells_capped dom book fun i j k a l e => by
    obtain ⟨x, s⟩ := input i j k a l e
    exact ⟨ofHat x, s⟩

#print axioms cells_capped
#print axioms directAt
#print axioms invoiceAt
#print axioms checkedInvoiceHatAt
#print axioms checkedInvoiceHat'
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
