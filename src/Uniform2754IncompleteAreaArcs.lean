import Uniform2754IncompleteSideScale
import Uniform2754IncompletePrefixExactArea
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

def SidePrice (D : Cover.Band Spot) (g stop : ℤ) (w : Spot → ℚ) (scale v : ℕ) :=
  ∃ arc : ℤ → Spot → ℕ, Arcs D (slotsHere 1 11) g stop w scale arc ∧
    units D (slotsHere 1 11) g stop scale arc 0 0 ≤ v

theorem sideLimit {D : Cover.Band Spot} {g stop : ℤ} {w : Spot → ℚ} {scale v : ℕ}
    (price : SidePrice D g stop w scale v) (hg : 0 ≤ g) (hy : 0 ≤ stop) (n : ℕ) :
    sideReplay (D.side stop) (slotsHere 1 11) g stop w n (-1) 0 ≤ (v:ℚ)/scale := by
  obtain ⟨arc,A,hv⟩ := price
  have h := replayBound (arcTable _ _ _ _ _ _ _ A) hg n (-1) 0 le_rfl le_rfl hy
  rw [neg_add_cancel] at h
  exact h.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hv) (Nat.cast_nonneg _))

def UnitCheck (m L : ℕ) (p : ℚ) (f : ℤ → Spot → ℚ) (cap : ℚ) :=
  ∃ (scale : ℕ) (l r : ℤ → ℕ), 0 < scale ∧
    (∀ y ∈ Icc (0:ℤ) (2048-L),
      SidePrice intervals ((L:ℤ)-1) y (unitFee m p (f y)) scale (l y) ∧
      SidePrice (intervals.flip 2048) L (2048-y-L) (unitFee m p (f y)) scale (r y)) ∧
    ((∑ y ∈ Icc (0:ℤ) (2048-L), l y * r y : ℕ) : ℚ) ≤ cap * (scale : ℚ)^2

theorem unitLimit {m L : ℕ} {p cap : ℚ} {f : ℤ → Spot → ℚ} (hl : 1 ≤ L) (hp : 0 ≤ p)
    (hf : ∀ y z, 1 ≤ f y z) (price : UnitCheck m L p f cap) (q : ℕ) :
    unitTotal m q L p f ≤ cap := by
  obtain ⟨scale,l,r,pos,sides,bill⟩ := price
  unfold unitTotal
  refine le_trans (sum_le_sum fun y hy => ?_) (scaledBill _ l r pos bill)
  obtain ⟨lo,hi⟩ := mem_Icc.mp hy
  obtain ⟨a,b⟩ := sides y hy
  have lcap := sideLimit a (by omega) lo (q+2)
  have rcap := sideLimit b (by omega) (by omega) (q+2)
  unfold leftBill rightBill
  exact mul_le_mul lcap rcap (replayNN _ _ _ _ _ (unitNN m hp (hf y)) _ _ _)
    (by positivity)

theorem areaEntries {m h : ℕ} {A : _root_.Uniform2754.IncompleteRows.Row t} (hl : 1 ≤ L)
    (res : t+11+h < 46 → ResidualCheck q (t+11) h ((L:ℤ)*size h).toNat)
    (v : Tilt q t h L)
    (terms : ∀ r ≤ q, Required (A.tilt L) r →
      (0 < r → labelPrice A.roots r 0 = 0) ∧
      ∃ x cap : ℚ, 0 < x ∧
        UnitCheck m L (A.tiltPrice L)
          (spotBonus (L:=L) exactFollow v A.roots r (A.tiltPrice L) x) cap ∧
        areaScale (L:=L) v A.roots r (A.tiltPrice L) x * cap ≤
          (A.area L : ℚ) * ((A.tilt L).marks r : ℚ) * x^r) :
    ExactArea A m q L h := by
  refine ⟨res,v,fun r hr req => ?_⟩
  obtain ⟨zero,x,cap,hx,check,lim⟩ := terms r hr req
  have hp : 0 ≤ (A.tiltPrice L : ℚ) := (A.tiltPrice L).property
  have hf := spotOne (L:=L) exactFollowNN v A.roots r hp hx.le
  have pos := (areaSigns (L:=L) v A.roots r hp hx.le).1
  exact ⟨zero,x,hx,(mul_le_mul_of_nonneg_left (unitLimit hl hp hf check q) pos).trans lim⟩

#print axioms areaEntries
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
