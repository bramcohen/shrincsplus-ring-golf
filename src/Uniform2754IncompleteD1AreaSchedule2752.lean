import Uniform2754IncompleteD1Targets2752
import Uniform2754IncompleteD1AreaLanes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1.At2752
/-- Forest routes are chosen per length, count and level. Area routes
are chosen per length. Zero selects the path on either side. -/
structure Routes where
  forest : ℕ → ℕ → ℕ → ℕ
  area : ℕ → ℕ

def price (L : ℕ) : ℕ := if L = 7 then 6 else 5

def base (L : ℕ) : ℚ :=
  if L = 7 then 208781/200000 else
  if L = 8 then 1047991/1000000 else
  if L ≤ 16 then 540629/500000 else
  if L ≤ 32 then 584559/500000 else 683419/500000

def point (zero : Bool) : ℚ := if zero then 1/1000000 else 1/5

def schedule (b : Routes) : Schedule where
  forest L := decide (L ≤ 8)
  path := b.forest
  areaPath := b.area
  base := base
  price := price
  x _ r := point (decide (r = 0))

def height (L : ℕ) := 10 - Nat.clog 2 L

/-- The same two lane facts at L serve all dates and loads in range. -/
def Bank (cost : ℕ → Bool → ℚ) : Prop :=
  ∀ (L : ℕ), 7 ≤ L → L ≤ 36 → ∀ (z : Bool) (q t : ℕ),
    LaneFact q t L (height L) (price L) (base L) (point z) (cost L z)

def caps (cost : ℕ → Bool → ℚ) (L r : ℕ) := cost L (decide (r = 0))

theorem heights : ∀ L < 37, 7 ≤ L → height L ≤ 7 := by
  decide +kernel

theorem baseOne (L : ℕ) : 1 ≤ base L := by
  unfold base
  split_ifs <;> norm_num

theorem priceOne (L : ℕ) : 1 ≤ price L := by
  unfold price
  split <;> decide

theorem pointPos (z : Bool) : 0 < point z := by
  cases z <;> norm_num [point]

theorem activeLengths (b : Routes) {q m s : ℕ}
    (off : (schedule b).explicit q m (s+1) = false) : 7 ≤ s+1 := by
  by_contra h
  have live : useForest (schedule b).forest q (s+1) = true := by
    simp only [useForest, schedule, Bool.and_eq_true, decide_eq_true_eq]
    omega
  simp [Schedule.explicit, live] at off

theorem checkedCaps {cost : ℕ → Bool → ℚ} (bank : Bank cost) (b : Routes)
    (i : Fin 28) (j : Fin 44) (m : ℕ) (active : inRange j) (load : 4 ≤ i.val+1) :
    LaneCaps (schedule b) (caps cost) (i.val+1) (j.val+1) m := by
  apply laneCaps
  intro s hs off r _ _
  have lo := activeLengths b off
  have date := active.2
  have hi : s+1 ≤ 36 :=
    hs.trans_le (Secondary.bound load i.isLt (by omega) (by omega))
  have ht : height (s+1) = Secondary.height (j.val+1) (s+1) := by
    have hsHeight := heights (s+1) (by omega) lo
    change height (s+1) = min (35-(j.val+1)) (height (s+1))
    exact (min_eq_right (by omega)).symm
  refine ⟨height (s+1), price (s+1), base (s+1), point (decide (r = 0)), ht,
    max_eq_right (priceOne _), max_eq_left (baseOne _), ?_, bank (s+1) lo hi _ _ _⟩
  simp only [xOf, schedule]
  exact if_pos (pointPos (decide (r = 0)))

/-- Numerical data still needed per cell. The price catalog and the
moment comparison are common across all cells. Only the marker and the
dot products at the generated caps are required beyond the packed checks. -/
structure Certificates (cost : ℕ → Bool → ℚ) where
  M : Fin 44 → Fin 3 → Fin 28 → ℕ → ℚ≥0
  dom : ∀ j k i d, moments j k i d ≤ M j k i d
  book : hasPrices
  input : ∀ (i : Fin 28) (j : Fin 44) (k : Fin 3), inRange j → 4 ≤ i.val+1 →
    (i,j,k) ∉ emptyCases → ∃ (b : Routes) (x : CellCheckHatAt M T i j k),
      x.schedule = schedule b ∧
      MarkerWords x.schedule x.marker (i.val+1) (j.val+1) (Layout.minAge k (j.val+1)) ∧
      ∀ s < gapLimit (i.val+1) (j.val+1+11),
        x.schedule.explicit (i.val+1) (Layout.minAge k (j.val+1)) (s+1) = false →
        capDot x.schedule (caps cost) (i.val+1) (j.val+1) (s+1) ≤ x.areaDot (s+1)

theorem fromBank {cost : ℕ → Bool → ℚ} (bank : Bank cost) (data : Certificates cost) :
    totalCost gapRows ≤ 54113/100 := by
  apply checkedInvoiceHatAt T capped data.dom data.book
  intro i j k active lo nonempty
  obtain ⟨b,x,eq,markers,dots⟩ := data.input i j k active lo nonempty
  refine ⟨x, markers, areaWords x.schedule x.areaDot (caps cost) ?_ dots⟩
  rw [eq]
  exact checkedCaps bank b i j _ active lo

#print axioms heights
#print axioms baseOne
#print axioms priceOne
#print axioms pointPos
#print axioms activeLengths
#print axioms checkedCaps
#print axioms fromBank
end Stem.D1.At2752
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
