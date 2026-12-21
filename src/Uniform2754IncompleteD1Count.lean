import Uniform2754IncompleteSideTariff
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
open Layout Layout.Backward

variable {m q L h c : ℕ}

/-- Only counts above the length need a numerical price. -/
structure Charge (m q L h c : ℕ) where
  primary : _root_.Uniform2754.IncompleteRows.Primary
  start : StartChoice m q L h c primary
  bill : (ℕ → ℚ≥0) → ℚ≥0
  bound : L < c → ∀ M, primary.mass M q c ≤ bill M

def rated {n H d : ℕ} (a : Tariff n L H d)
    (age : n ≤ m) (ht : h ≤ H) (cap : c ≤ d) (width : (L:ℤ)*size h ≤ 2048) :
    Charge m q L h c :=
  let ex := a.offer (q := q) age ht cap width
  ⟨ex.choose,ex.choose_spec.1,fun M => a.bill M q c,fun _ => ex.choose_spec.2⟩

/-- The replay may use a loose primary choice when the associated marker is zero. -/
def unrated (few : c ≤ L) : Charge m q L h c := by
  let b : Threshold := fun _ _ _ => 0
  let v := unitTotal m q L 1 (byStart L h c b 1)
  let a : _root_.Uniform2754.IncompleteRows.Primary :=
    ⟨1,zero_lt_one,⟨max v 0,le_max_right _ _⟩,fun _ => 0⟩
  refine ⟨a,⟨b,fun _ _ _ => le_rfl,Or.inl ?_⟩,fun _ => 0,fun h => False.elim (by omega)⟩
  exact le_max_left v 0

theorem Charge.total (a : Charge m q L h c) (M : ℕ → ℚ≥0)
    {z : ℚ≥0} (short : c ≤ L → z = 0) :
    a.primary.mass M q c * z ≤ a.bill M * z := by
  by_cases h : c ≤ L
  · rw [short h,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (a.bound (by omega) M) zero_le

#print axioms rated
#print axioms unrated
#print axioms Charge.total
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
