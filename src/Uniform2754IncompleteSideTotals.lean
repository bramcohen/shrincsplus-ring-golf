import Uniform2754IncompleteSideBlock
import Uniform2754IncompleteSidePricing
import Uniform2754IncompleteSideScale

namespace Uniform2754.SideEval
open Finset

theorem blockSum (m L h c p scale n : ℕ) :
    block m L h c p scale 0 n = ∑ y ∈ range n, pair m L h c p scale y := by
  induction n with
  | zero => simp [block]
  | succ n ih => rw [block,ih,zero_add,sum_range_succ]

theorem allStarts (m L h c p scale : ℕ) :
    block m L h c p scale 0 (2049-L) =
      ∑ y ∈ Icc (0:ℤ) (2048-L), pair m L h c p scale y.toNat := by
  rw [blockSum]
  refine sum_bij' (fun i _ => (i:ℤ)) (fun y _ => y.toNat) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Icc]
    omega
  · intro y hy
    rw [mem_Icc] at hy
    rw [mem_range]
    omega
  · intro i _
    simp
  · intro y hy
    exact Int.toNat_of_nonneg (mem_Icc.mp hy).1
  intro i _
  simp

end Uniform2754.SideEval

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
open _root_.Uniform2754.SideEval

theorem generatedChoice (m q L h c p scale : ℕ) (P : _root_.Uniform2754.IncompleteRows.Primary)
    (hl : 1 ≤ L) (hp : 0 < p) (pos : 0 < scale) (width : (L:ℤ)*size h ≤ 2048)
    (price : (P.p:ℚ) = (p:ℚ)/1000)
    (bill : (_root_.Uniform2754.SideEval.block m L h c p scale 0 (2049-L) : ℚ) ≤
      (P.scalar:ℚ)*(scale:ℚ)^2) : StartChoice m q L h c P := by
  let S := Icc (0:ℤ) (2048-L)
  have ex : ∀ y : ℤ, ∃ b : ℕ → Spot → ℚ, (∀ i z, 0 ≤ b i z) ∧
      (y ∈ S → Quoted L h c y.toNat b ∧ Quoted L h c (2048-y.toNat-L) (reverseThreshold b)) := by
    intro y
    by_cases hy : y ∈ S
    · obtain ⟨lo,hi⟩ := mem_Icc.mp hy
      obtain ⟨b,l,r⟩ := splitQuote L h c y.toNat (2048-y.toNat-L) width (by omega)
      exact ⟨b,l.1,fun _ => ⟨l,r⟩⟩
    exact ⟨fun _ _ => 0,fun _ _ => le_rfl,fun h => (hy h).elim⟩
  choose b nn quotes using ex
  refine ⟨b,nn,Or.inl ?_⟩
  rw [price,sameSide _ _ _ _ _ _ nn]
  let l := fun y : ℤ => _root_.Uniform2754.SideEval.side m L h c p (L-1) y.toNat scale
  let r := fun y : ℤ => _root_.Uniform2754.SideEval.side m L h c p L (2048-y.toNat-L) scale
  rw [allStarts] at bill
  refine le_trans (sum_le_sum fun y hy => ?_) (scaledBill S l r pos bill)
  obtain ⟨lo,hi⟩ := mem_Icc.mp hy
  obtain ⟨a,d⟩ := quotes y hy
  have lcap := generatedSide m q L h c p (L-1) y.toNat scale hp (by omega) pos a
  have rcap := generatedSide m q L h c p L (2048-y.toNat-L) scale hp (by omega) pos d
  change oneSide _ _ _ _ _ _ _ _ _ ≤ (l y:ℚ)/scale at lcap
  change oneSide _ _ _ _ _ _ _ _ _ ≤ (r y:ℚ)/scale at rcap
  have ln : ((L-1:ℕ):ℤ) = (L:ℤ)-1 := by omega
  have rn : ((2048-y.toNat-L:ℕ):ℤ) = 2048-y-L := by omega
  rw [ln,Int.toNat_of_nonneg lo] at lcap
  rw [rn] at rcap
  have pp : (0:ℚ) ≤ (p:ℚ)/1000 := by positivity
  refine mul_le_mul lcap rcap ?_ (by positivity)
  exact replayNN _ _ _ _ _ (unitNN m pp (scalarBonusOne L h c d.1 pp (2048-y-L))) _ _ _

#print axioms generatedChoice
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
