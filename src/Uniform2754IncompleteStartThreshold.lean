import Uniform2754IncompletePrefixScalarInvoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

def byStart (L h c : ℕ) (b : ℤ → ℕ → Spot → ℚ) (p : ℚ) (y : ℤ) :=
  scalarBonus L h c (b y) p y

theorem startSide (m q L h c : ℕ) {b : ℤ → ℕ → Spot → ℚ} (nn : ∀ y i z, 0 ≤ b y i z)
    {p : ℚ} (hp : 0 < p) :
    ∑ o ∈ reduced m q L, scalarCost L h c (b o.start) p o ≤
      unitTotal m q L p (byStart L h c b p) := by
  refine (unitBound m q L _ (c:=1) zero_le_one hp.le _
    (fun y => scalarBonusOne L h c (nn y) hp.le y) ?_).trans (one_mul _).le
  intro o
  rw [scalarFactor L h c (b o.start) hp,one_mul]

theorem startInvoice (m q L h c : ℕ) {b : ℤ → ℕ → Spot → ℚ} (nn : ∀ y i z, 0 ≤ b y i z)
    (P : _root_.Uniform2754.IncompleteRows.Primary)
    (cap : unitTotal m q L P.p (byStart L h c b P.p) ≤ (P.scalar : ℚ)) :
    Nonempty (OutlineInvoice (reduced m q L) q L h c P) := by
  have hp : 0 < (P.p : ℚ) := P.positive
  refine ⟨⟨fun o => scalarCost L h c (b o.start) P.p o,fun _ _ => 0,?_,fun _ _ _ _ => le_rfl,
    (startSide m q L h c nn hp).trans cap,?_,fun o _ => ⟨b o.start,nn o.start,Or.inr le_rfl⟩⟩⟩
  · intro o _
    rw [scalarFactor L h c (b o.start) hp]
    exact mul_nonneg (by positivity) (trailNN _ (fun z =>
      zero_le_one.trans (scalarBonusOne L h c (nn o.start) hp.le o.start z)) _)
  intro e _
  rw [sum_const_zero]
  exact (P.degree e).property

#print axioms startInvoice
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
