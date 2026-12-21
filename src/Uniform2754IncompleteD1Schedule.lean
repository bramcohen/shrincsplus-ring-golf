import Uniform2754IncompleteD1Select
import Uniform2754IncompleteBooks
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

def firstWindows : Windows :=
  ⟨_root_.Uniform2754.IncompleteBooks.counts,_root_.Uniform2754.IncompleteBooks.checked⟩

def routeAt (t b : ℕ) : {r : _root_.Uniform2754.IncompleteRows.Route // _root_.Uniform2754.IncompleteRows.Route.allowed t r} :=
  if h : _root_.Uniform2754.IncompleteRows.Route.allowed t (.cut b) then
    ⟨.cut b,h⟩
  else ⟨.path,True.intro⟩

def unitTilt (q t h L : ℕ) (x : ℚ) : Tilt q t h L := by
  let b := max x 1
  let w := ((L:ℤ)*size h).toNat
  let n := w - residual q (t+11) h w
  have pos : 0 < b := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨b,⟨(b^n)⁻¹,by positivity⟩,le_max_right _ _,?_⟩
  change 1 ≤ (b^n)⁻¹ * b^n
  exact (inv_mul_cancel₀ (pow_ne_zero n pos.ne')).symm.le

structure Schedule where
  forest : ℕ → Bool
  path : ℕ → ℕ → ℕ → ℕ
  areaPath : ℕ → ℕ
  base : ℕ → ℚ
  price : ℕ → ℕ
  x : ℕ → ℕ → ℚ

namespace Schedule

def explicit (a : Schedule) (q m L : ℕ) :=
  useForest a.forest q L || decide (L ≤ 8 ∧ Layout.Backward.maxTravel m q L < 2048-L)

def bill (a : Schedule) (book : hasPrices) (M : ℕ → ℚ≥0)
    (q t m : ℕ) (hi : q ≤ 28) : Bill t q m where
  windows := firstWindows
  explicitForest := a.explicit q m
  short := by
    intro L e
    simp only [explicit,useForest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at e
    omega
  charges := by
    intro L e reach c _ le
    have live : useForest a.forest q L = true := by
      simp only [explicit,Bool.or_eq_true,decide_eq_true_eq] at e
      exact e.resolve_right (fun h => reach h.2)
    exact (chooseCount book M m t live hi le).choose
  path := fun L c b => routeAt t (a.path L c b)
  areaPath := fun L => routeAt t (a.areaPath L)
  tilt := fun L => unitTilt q t _ L (a.base L)
  price := fun L => (max 1 (a.price L):ℕ) / (1000:ℚ≥0)
  pos := by
    intro L
    have := (show 0 < max 1 (a.price L) by omega)
    positivity
  x := fun L r => if 0 < a.x L r then a.x L r else 1
  xpos := by
    intro L r
    split <;> first | assumption | exact zero_lt_one

#print axioms bill
end Schedule
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
