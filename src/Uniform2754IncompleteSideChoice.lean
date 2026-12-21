import Uniform2754IncompleteSideTotal
import Uniform2754IncompleteSideScale
import Uniform2754IncompleteStartChoice
import Uniform2754IncompletePrefixSideBudget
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

namespace Backward

def Quote (m L h c : ℕ) (p : ℚ) (b : ℕ → Spot → ℚ) (g y : ℤ) (v : ℚ) :=
  ∃ V : ℤ → ℤ → ℚ, Table intervals (slotsHere 1 11) g y
    (unitFee m p (scalarBonus L h c b p y)) V ∧ V 0 0 ≤ v

theorem covers {m L h c : ℕ} {p : ℚ} {b : ℕ → Spot → ℚ} {g y : ℤ} {v : ℚ}
    (price : Quote m L h c p b g y v) (hg : 0 ≤ g) (hy : 0 ≤ y) (q : ℕ) :
    oneSide m q L h c p b g y ≤ v := by
  obtain ⟨V,T,cap⟩ := price
  refine le_trans ?_ cap
  have h := replayBound T hg (q+2) (-1) 0 le_rfl le_rfl hy
  rw [neg_add_cancel] at h
  exact h

theorem scalarTables (m q L h c : ℕ) (hl : 1 ≤ L)
    (P : _root_.Uniform2754.IncompleteRows.Primary)
    {b : Threshold} (nn : ∀ y i z, 0 ≤ b y i z) (l r : ℤ → ℚ)
    (left : ∀ y ∈ Icc (0:ℤ) (2048-L), Quote m L h c P.p (b y) ((L:ℤ)-1) y (l y))
    (right : ∀ y ∈ Icc (0:ℤ) (2048-L),
      Quote m L h c P.p (reverseThreshold (b y)) L (2048-y-L) (r y))
    (bill : ∑ y ∈ Icc (0:ℤ) (2048-L), l y * r y ≤ (P.scalar : ℚ)) :
    StartChoice m q L h c P := by
  refine ⟨b,nn,Or.inl ?_⟩
  rw [sameSide _ _ _ _ _ _ nn]
  refine le_trans (sum_le_sum fun y hy => ?_) bill
  obtain ⟨lo,hi⟩ := mem_Icc.mp hy
  have lcap := covers (left y hy) (by omega) lo q
  have rcap := covers (right y hy) (by omega) (by omega) q
  have pos (a : ℕ → Spot → ℚ) (na : ∀ i z, 0 ≤ a i z) (g s : ℤ) :
      0 ≤ oneSide m q L h c P.p a g s :=
    replayNN _ _ _ _ _ (unitNN m P.p.property (scalarBonusOne L h c na P.p.property s)) _ _ _
  exact mul_le_mul lcap rcap (pos _ (fun i z => nn y i (reflectSpot z)) _ _)
    ((pos _ (nn y) _ _).trans lcap)

def Entry (m L h c : ℕ) (p : ℚ) (b : ℕ → Spot → ℚ) (g y : ℤ) (scale v : ℕ) :=
  ∃ arc : ℤ → Spot → ℕ, Arcs intervals (slotsHere 1 11) g y
    (unitFee m p (scalarBonus L h c b p y)) scale arc ∧
    units intervals (slotsHere 1 11) g y scale arc 0 0 ≤ v

theorem entryQuote {m L h c : ℕ} {p : ℚ} {b : ℕ → Spot → ℚ} {g y : ℤ} {scale v : ℕ}
    (e : Entry m L h c p b g y scale v) : Quote m L h c p b g y ((v:ℚ)/scale) := by
  obtain ⟨arc,A,hv⟩ := e
  exact ⟨_,arcTable _ _ _ _ _ _ _ A,
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hv) (Nat.cast_nonneg _)⟩

theorem scalarEntries (m q L h c : ℕ) (hl : 1 ≤ L)
    (P : _root_.Uniform2754.IncompleteRows.Primary)
    {b : Threshold} (nn : ∀ y i z, 0 ≤ b y i z) (l r : ℤ → ℕ) {scale : ℕ} (pos : 0 < scale)
    (left : ∀ y ∈ Icc (0:ℤ) (2048-L), Entry m L h c P.p (b y) ((L:ℤ)-1) y scale (l y))
    (right : ∀ y ∈ Icc (0:ℤ) (2048-L),
      Entry m L h c P.p (reverseThreshold (b y)) L (2048-y-L) scale (r y))
    (bill : ((∑ y ∈ Icc (0:ℤ) (2048-L), l y * r y : ℕ) : ℚ) ≤
      (P.scalar : ℚ) * (scale : ℚ)^2) :
    StartChoice m q L h c P :=
  scalarTables m q L h c hl P nn (fun y => (l y : ℚ)/scale) (fun y => (r y : ℚ)/scale)
    (fun y h => entryQuote (left y h)) (fun y h => entryQuote (right y h))
    (scaledBill _ l r pos bill)

#print axioms scalarEntries
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
