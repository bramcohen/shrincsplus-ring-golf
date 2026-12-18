import Uniform2753Moment
import Uniform2753Intervals
import Uniform2753ScalarJoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass






open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}





open Forest Forest.Walk


variable {g : ℕ} {y : ℤ} {p : ℚ}

open Arrival
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census

structure SidePair (g : ℕ) where
  S : Finset Tile
  T : Finset Tile
  A : ℤ → ℤ → ℚ
  B : ℤ → ℤ → ℚ
  left : Forward Forest.sides S (g-1) 2047 (wholeTile g (1/134)) A
  right : Forward (Forest.sides.flip 2048) T g 2047 (wholeTile g (1/134)) B

def SidePair.price (s : SidePair g) := ∑ y ∈ possibleStarts g, productSide g s.A s.B y

def Covered (j g : ℕ) (C : ℚ) : Prop :=
  0 ≤ C ∧ ∃ M : PooledRows.Cell → ℕ → ℚ,
    (∀ c ∈ PooledRows.eligible g, MomentCover c j g (M c)) ∧
    ∀ d, gapShifted g d (fun t => ∑ c ∈ PooledRows.eligible g,
      openWeight j c * confined (c.2.val+1) (M c) t) * 134^d ≤ C

theorem pooledOpen (lo : 32 ≤ j) (hi : j < 34) (pg : 0 < g) (small : g ≤ 28)
    (s : SidePair g) {C : ℚ} (ok : Covered j g C) :
    (∑ c ∈ PooledRows.eligible g, PooledRows.openItem j g c) ≤ C * s.price := by
  obtain ⟨hc,M,cert,env⟩ := ok
  exact forwardCharge (PooledRows.eligible g) (fun c => confined (c.2.val+1) (M c))
    (openWeight j) (PooledRows.openItem j g) pg s.left s.right hc env
    (openBound lo hi pg small M cert)

theorem jointResidual (p : ℚ)
    (proj : (∑ c ∈ PooledRows.upperCells, adjustment c.1 c.2) ≤ p)
    (C : ℕ → ℕ → ℚ) (cost : ℕ → ℚ)
    (sides : ∀ g ∈ Icc 1 28, ∃ s : SidePair g, cost g = s.price)
    (ok : ∀ j ∈ ({32,33} : Finset ℕ), ∀ g ∈ Icc 1 28, Covered j g (C j g))
    (budget : p + (∑ g ∈ Icc 1 28, C 32 g * cost g) +
      (∑ g ∈ Icc 1 28, C 33 g * cost g) ≤ 157224060) :
    (∑ k, ∑ i, PooledRows.sparePart k i) ≤ 157224060 := by
  refine le_trans (PooledRows.residualLimit p (fun j g => C j g * cost g) proj ?_) budget
  intro j hj g hg
  obtain ⟨s,e⟩ := sides g hg
  rw [e]
  have h := ok j hj g hg
  simp only [mem_insert,mem_singleton] at hj
  simp only [mem_Icc] at hg
  exact pooledOpen (by omega) (by omega) (by omega) (by omega) s h
#print axioms jointResidual
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
