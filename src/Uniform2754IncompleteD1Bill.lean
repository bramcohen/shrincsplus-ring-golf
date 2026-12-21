import Uniform2754IncompleteD1Exact
import Uniform2754IncompleteD1Count
import Uniform2754IncompleteD1ShortMarker
import Uniform2754IncompleteD1ShortChord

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
variable {t q m : ℕ}

theorem levelZero (lo : 4 ≤ q) (hi : q ≤ 28) (time : 1 ≤ t) (top : t ≤ 28)
    {L c b : ℕ} (len : L ≤ 8) (level : b ≤ Secondary.height t L)
    (count : 2 ≤ c) (few : c ≤ L)
    (path : {r : _root_.Uniform2754.IncompleteRows.Route // _root_.Uniform2754.IncompleteRows.Route.allowed t r}) (a : Row t) :
    a.dot q (exactLevel q L c b path) = 0 := by
  apply sum_eq_zero
  intro r _
  apply mul_eq_zero_of_right
  apply chordZero
  intro e
  rw [markerValues,shortNode lo hi time top len level count few]
  exact Subtype.ext (show max (0:ℚ) 0 = 0 from max_self _)

structure Bill (t q m : ℕ) where
  windows : Windows
  explicitForest : ℕ → Bool
  short : ∀ L, explicitForest L = true → L ≤ 8
  charges : ∀ L, explicitForest L = true → ¬ Layout.Backward.maxTravel m q L < 2048-L →
    ∀ c, 2 ≤ c → c ≤ q → Charge m q L (Secondary.height t L) c
  path : ℕ → ℕ → ℕ → {r : _root_.Uniform2754.IncompleteRows.Route // _root_.Uniform2754.IncompleteRows.Route.allowed t r}
  areaPath : ℕ → {r : _root_.Uniform2754.IncompleteRows.Route // _root_.Uniform2754.IncompleteRows.Route.allowed t r}
  tilt : ∀ L : ℕ, Tilt q t (Secondary.height t L) L
  price : ℕ → ℚ≥0
  pos : ∀ L, 0 < price L
  x : ℕ → ℕ → ℚ
  xpos : ∀ L r, 0 < x L r

namespace Bill
variable (p : Bill t q m)

def plan : Plan t q m where
  windows := p.windows
  explicitForest := p.explicitForest
  short := p.short
  offers := fun L x y c u v =>
    ⟨(p.charges L x y c u v).primary,(p.charges L x y c u v).start⟩
  path := p.path
  areaPath := p.areaPath
  tilt := p.tilt
  price := p.price
  pos := p.pos
  x := p.x
  xpos := p.xpos

def priceAt (M : ℕ → ℚ≥0) (L c : ℕ) : ℚ≥0 :=
  if h : p.explicitForest L = true ∧ ¬ Layout.Backward.maxTravel m q L < 2048-L ∧
      2 ≤ c ∧ c ≤ q then
    (p.charges L h.1 h.2.1 c h.2.2.1 h.2.2.2).bill M
  else 0

def marker (M : ℕ → ℚ≥0) (L c : ℕ) : ℚ≥0 :=
  ((p.plan.levels L c).map ((p.plan.row M).dot q)).sum

theorem markerZero (M : ℕ → ℚ≥0) (lo : 4 ≤ q) (hi : q ≤ 28) (time : 1 ≤ t)
    (top : t ≤ 28) {L c : ℕ} (len : L ≤ 8) (count : 2 ≤ c) (few : c ≤ L) :
    p.marker M L c = 0 := by
  rw [marker,Plan.levels,List.map_ofFn,List.sum_ofFn]
  exact sum_eq_zero fun i _ => levelZero lo hi time top len (Nat.succ_le_of_lt i.isLt)
    count few _ _

theorem countBound (M : ℕ → ℚ≥0) (lo : 4 ≤ q) (hi : q ≤ 28) (time : 1 ≤ t)
    (top : t ≤ 28) (L c : ℕ) :
    (p.plan.primary L c).mass M q c * p.marker M L c ≤ p.priceAt M L c * p.marker M L c := by
  unfold priceAt
  by_cases h : p.explicitForest L = true ∧ ¬ Layout.Backward.maxTravel m q L < 2048-L ∧
      2 ≤ c ∧ c ≤ q
  · rw [dif_pos h,Plan.primary,dif_pos (show p.plan.explicitForest L = true ∧ _ from h)]
    exact (p.charges L h.1 h.2.1 c h.2.2.1 h.2.2.2).total M
      (p.markerZero M lo hi time top (p.short L h.1) h.2.2.1)
  rw [dif_neg h,Plan.primary,dif_neg (show ¬ (p.plan.explicitForest L = true ∧ _) from h)]
  simp [Primary.mass]

def atLength (M : ℕ → ℚ≥0) (L : ℕ) : ℚ≥0 :=
  if p.explicitForest L then
    ∑ c ∈ range (q+1), p.priceAt M L c * p.marker M L c
  else premium M q 0 (p.price L) * (p.plan.row M).dot q (p.plan.areaTerm L)

theorem bound (M : ℕ → ℚ≥0) (lo : 4 ≤ q) (hi : q ≤ 28) (time : 1 ≤ t)
    (top : t ≤ 28) (L : ℕ) :
    (p.plan.row M).atLength q L ≤ p.atLength M L := by
  by_cases h : p.explicitForest L = true
  · rw [Row.atLength,if_pos (show (p.plan.row M).explicitForest L = true from h),
      atLength,if_pos h]
    exact sum_le_sum fun c _ => p.countBound M lo hi time top L c
  rw [Row.atLength,if_neg (show ¬ (p.plan.row M).explicitForest L = true from h),
    atLength,if_neg h]
  change premium M q 0 (p.price L) * 1 * _ ≤ _
  rw [mul_one]
  exact le_rfl

#print axioms bound
end Bill
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
