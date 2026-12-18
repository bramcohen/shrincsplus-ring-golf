import Uniform2754ChainWarmProofTraceMerge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward
namespace RoundedRates
namespace Send
open PhysicalSum.ChainRim.Temperature (joint)

abbrev Turn := ℕ × ℕ × ℕ × ℕ × ℕ

def allowed (s : Marked) (n : ℕ) : Finset Turn :=
  range (s.two+1) ×ˢ range (s.base.two-s.two+1) ×ˢ
  range (s.three+1) ×ˢ range (s.base.three-s.three+1) ×ˢ range (n+1)

def edge (s : Marked) (n : ℕ) (x : Turn) :=
  s.two.choose x.1 * 4^x.1 * ((s.base.two-s.two).choose x.2.1 * 2^x.2.1) *
  (s.three.choose x.2.2.1 * 4^x.2.2.1) *
  ((s.base.three-s.three).choose x.2.2.2.1 * 2^x.2.2.2.1) * n.choose x.2.2.2.2

def shift (x : Turn) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) :=
  let a := x.1+x.2.1
  let b := x.2.2.1+x.2.2.2.1
  f (a+b+x.2.2.2.2) a x.1 b x.2.2.1

theorem constantRate (u : ℕ) (w : Fin 11) (h : 5≤w.val) : current u w = 1 := by
  unfold current startRate Reentry.num Reentry.den
  simp only [if_neg (show w.val ≠ 0 by omega),if_neg (show ¬w.val ≤ 2 by omega),
    if_neg (show w.val ≠ 3 by omega),if_neg (show w.val ≠ 4 by omega)]
  norm_num

theorem edgeSum (s : Marked) (n : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) :
    Offset.planned s n 1 f = ∑ x ∈ allowed s n,(edge s n x:ℚ) * shift x f := by
  simp only [allowed,sum_product,Offset.planned,dualScan,scan,mul_sum]
  iterate 5
    apply sum_congr rfl
    intro i _
  simp only [edge,shift,Cohorts.unit,one_pow,mul_one]
  push_cast
  ring

theorem turnMonotone (s : Marked) (n : ℕ) {f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ}
    (h : ∀ x ∈ allowed s n, shift x f ≤ shift x g) :
    Offset.planned s n 1 f ≤ Offset.planned s n 1 g := by
  rw [edgeSum,edgeSum]
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (by positivity)

#print axioms turnMonotone
