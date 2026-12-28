import Uniform2754IncompleteD1CellCheckHat
import Uniform2754IncompleteAreaGenerated
/-!
# The D1 area words from generated lanes

`AreaWords` (`Uniform2754IncompleteD1CellCheckHat`) is the area half of `CellCheckHat.Sound`:
at every length on the area route, the area dot product of the schedule is at most the word
`ad L`.  This module reduces it to two inputs:

* `LaneCaps`: a cap on each unit total at the first generation `m = 0`, for every root `r ≠ 1`.
  Each cap is what one generated lane proves (`LaneFact`, the shape of the generated theorem
  `probeTerminal` of `generators/AreaForward`), at the schedule's price, base and `x`.
* the dot product with the caps in place of the unit totals, at most `ad L`.

The root `r = 1` carries no rate (`rateOne`), and a total at first generation `m` is at most the
total at `0` (`unitAge`), so the lanes are generated once, at `m = 0`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

/-- The root `1` carries no rate on either route. -/
theorem rateOne (W : Windows) (R : Roots) (rho : ℕ → ℚ≥0) (q t : ℕ) (v : _root_.Uniform2754.IncompleteRows.Route) :
    rate W R rho q t 1 v = 0 := by
  cases v <;> simp [rate, chord]

/-- A side replay grows with its tile prices. -/
theorem replayLe {D : Cover.Band Spot} {tiles : Finset Spot} {g stop : ℤ} {p p' : Spot → ℚ}
    (nn : ∀ z, 0 ≤ p z) (le : ∀ z, p z ≤ p' z) (n : ℕ) (l r : ℤ) :
    Layout.sideReplay D tiles g stop p n l r ≤ Layout.sideReplay D tiles g stop p' n l r := by
  induction n generalizing l r with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [Layout.sideReplay]
    refine add_le_add le_rfl (sum_le_sum fun z _ => ?_)
    exact mul_le_mul (le z) (ih _ _) (Layout.replayNN D tiles g stop p nn n _ _)
      ((nn z).trans (le z))

/-- A unit total at first generation `m` is at most the total at `0`. -/
theorem unitAge (m q L : ℕ) {p : ℚ} (hp : 0 ≤ p) {f : ℤ → Spot → ℚ} (hf : ∀ y z, 1 ≤ f y z) :
    Layout.unitTotal m q L p f ≤ Layout.unitTotal 0 q L p f := by
  unfold Layout.unitTotal
  have nn (k : ℕ) (y : ℤ) := Layout.unitNN k hp (hf y)
  have le (y : ℤ) (z : Spot) : Layout.unitFee m p (f y) z ≤ Layout.unitFee 0 p (f y) z := by
    have := Layout.unitNN 0 hp (hf y) z
    unfold Layout.unitFee at this ⊢
    split
    · simp
    · simpa using this
  refine sum_le_sum fun y _ => ?_
  unfold Layout.leftBill Layout.rightBill
  exact mul_le_mul (replayLe (nn m y) (le y) _ _ _) (replayLe (nn m y) (le y) _ _ _)
    (Layout.replayNN _ _ _ _ _ (nn m y) _ _ _) (Layout.replayNN _ _ _ _ _ (nn 0 y) _ _ _)

/-- The tilt of length `L` in schedule `a`. -/
abbrev tiltOf (a : Schedule) (q t L : ℕ) : Tilt q t (Secondary.height t L) L :=
  unitTilt q t (Secondary.height t L) L (a.base L)

theorem tiltBase (a : Schedule) (q t L : ℕ) : (tiltOf a q t L).base = max (a.base L) 1 := rfl

theorem priceCast (a : Schedule) (L : ℕ) :
    ((priceOf a L : ℚ≥0) : ℚ) = ((max 1 (a.price L) : ℕ) : ℚ) / 1000 := by
  unfold priceOf
  push_cast
  rfl

theorem xPos (a : Schedule) (L r : ℕ) : 0 < xOf a L r := by
  unfold xOf
  split
  · assumption
  · exact zero_lt_one

/-- What one generated lane proves: at length `L`, price `P/1000`, base `B` and `x = X`, every
unit total at a root `r ≠ 1`, first generation `0`, is at most `C`, for any tilt of base `B` at a
date `t` whose height is the lane's `h`. -/
def LaneFact (q t L h P : ℕ) (B X C : ℚ) : Prop :=
  ∀ (v : Tilt q t (Secondary.height t L) L) (r : ℕ), r ≠ 1 → v.base = B →
    h = Secondary.height t L →
    Layout.unitTotal 0 q L ((P:ℚ)/1000)
      (Layout.spotBonus (L:=L) exactFollow v Terminal.grid r ((P:ℚ)/1000) X) ≤ C

/-- The caps the lanes give: at every length on the area route and every root `r ≠ 1`, the unit
total of the schedule at first generation `0` is at most `cap L r`. -/
def LaneCaps (a : Schedule) (cap : ℕ → ℕ → ℚ) (q t m : ℕ) : Prop :=
  ∀ s < gapLimit q (t+11), a.explicit q m (s+1) = false → ∀ r ≤ q, r ≠ 1 →
    Layout.unitTotal 0 q (s+1) (priceOf a (s+1))
      (Layout.spotBonus (L:=s+1) exactFollow (tiltOf a q t (s+1)) Terminal.grid r
        (priceOf a (s+1)) (xOf a (s+1) r)) ≤ cap (s+1) r

/-- One lane per (length, root): the lane's price, base and `x` are the schedule's. -/
theorem laneCaps (a : Schedule) (cap : ℕ → ℕ → ℚ) {q t m : ℕ}
    (lanes : ∀ s < gapLimit q (t+11), a.explicit q m (s+1) = false → ∀ r ≤ q, r ≠ 1 →
      ∃ (h P : ℕ) (B X : ℚ), h = Secondary.height t (s+1) ∧ max 1 (a.price (s+1)) = P ∧
        max (a.base (s+1)) 1 = B ∧ xOf a (s+1) r = X ∧ LaneFact q t (s+1) h P B X (cap (s+1) r)) :
    LaneCaps a cap q t m := by
  intro s hs e r hr r1
  obtain ⟨h, P, B, X, hh, hP, hB, hX, fact⟩ := lanes s hs e r hr r1
  have := fact (tiltOf a q t (s+1)) r r1 (by rw [tiltBase, hB]) hh
  rw [priceCast, hP, hX]
  exact this

/-- The area dot product with the caps in place of the unit totals. -/
def capDot (a : Schedule) (cap : ℕ → ℕ → ℚ) (q t L : ℕ) : ℚ≥0 :=
  ∑ r ∈ range (q+1), rate firstWindows Terminal.grid Terminal.repairPrice q t r
      (routeOf t (a.areaPath L)).val *
    nonnegPart (Layout.areaScale (L:=L) (tiltOf a q t L) Terminal.grid r (priceOf a L) (xOf a L r) *
      cap L r / xOf a L r ^ r)

/-- **The D1 area words from the lanes.**  Caps from the generated lanes and a dot product
check at the caps give `AreaWords`, the area half of `CellCheckHat.Sound`. -/
theorem areaWords (a : Schedule) (ad : ℕ → ℚ≥0) (cap : ℕ → ℕ → ℚ) {q t m : ℕ}
    (lanes : LaneCaps a cap q t m)
    (dots : ∀ s < gapLimit q (t+11), a.explicit q m (s+1) = false → capDot a cap q t (s+1) ≤ ad (s+1)) :
    AreaWords a ad q t m := by
  intro s hs e
  refine le_trans ?_ (dots s hs e)
  unfold dotOf areaTermOf capDot
  refine sum_le_sum fun r hr => ?_
  by_cases r1 : r = 1
  · subst r1
    rw [rateOne, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hr' : r ≤ q := Nat.lt_succ_iff.mp (mem_range.mp hr)
  have hp : (0:ℚ) ≤ (priceOf a (s+1) : ℚ) := (priceOf a (s+1)).property
  have hx := xPos a (s+1) r
  have one (y : ℤ) (z : Spot) : 1 ≤ Layout.spotBonus (L:=s+1) exactFollow (tiltOf a q t (s+1))
      Terminal.grid r (priceOf a (s+1)) (xOf a (s+1) r) y z :=
    Layout.spotOne (fun _ _ _ => exactFollowNN _ _ _) _ _ r hp hx.le y z
  have tot := (unitAge m q (s+1) hp one).trans (lanes s hs e r hr' r1)
  have sc := (Layout.areaSigns (L:=s+1) (tiltOf a q t (s+1)) Terminal.grid r hp hx.le).1
  change nonnegPart _ ≤ nonnegPart _
  unfold nonnegPart
  refine Subtype.mk_le_mk.mpr (max_le_max ?_ le_rfl)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left tot sc) (pow_pos hx r).le

#print axioms rateOne
#print axioms unitAge
#print axioms laneCaps
#print axioms areaWords
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
