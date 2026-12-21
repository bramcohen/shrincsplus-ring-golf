import Uniform2754IncompleteForestOffsets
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
namespace Forest


/-- Cells reached at a positive endpoint have an incoming arc. Its left
endpoint gives an upper bound on the number of slices we need to read. -/
def cell (g : ℤ) (h : ℕ) (d y : ℤ) (k : ℕ) :=
  (y = 0 ∧ k ≤ d.toNat+1) ∨ ∃ z ∈ slotsHere g h, (arcs g h).right z = y ∧
    (arcs g h).left z ≤ y+d-k

theorem cell_down {g d y : ℤ} {h k : ℕ} (a : cell g h d y (k+1)) : cell g h d y k := by
  rcases a with ⟨rfl,hk⟩|⟨z,hz,rfl,le⟩
  · exact Or.inl ⟨rfl,by omega⟩
  exact Or.inr ⟨z,hz,rfl,by omega⟩

theorem cell_next {g d y : ℤ} {h k : ℕ} {z : Spot}
    (hz : z ∈ slice g h d y (y+d-k)) :
    cell g h d ((arcs g h).right z) ((arcs g h).right z-y).toNat := by
  obtain ⟨mem,_,eq,_,lt⟩ := mem_filter.mp hz
  exact Or.inr ⟨z,mem,rfl,by omega⟩

abbrev ScanCache := ℕ → ℤ → Bool → ℕ → ℕ

structure ScanTable (g : ℤ) (h : ℕ) (d : ℤ) (w : Spot → ℕ) (x cap : ℕ) (A : ScanCache) : Prop where
  done : ∀ y need k, cell g h d y k →
    (if g*size h ≤ y+d ∧ need = false then 1 else 0) = A 0 y need k
  empty : ∀ c < cap, ∀ y need, cell g h d y 0 → 0 = A (c+1) y need 0
  step : ∀ c < cap, ∀ y need k, cell g h d y (k+1) →
    A (c+1) y need k +
      (∑ z ∈ slice g h d y (y+d-k),
        A c ((arcs g h).right z) (need && decide (z.1+1 ≠ h))
          ((arcs g h).right z-y).toNat * (1+w z*x)) = A (c+1) y need (k+1)

theorem ScanTable.reads {g d : ℤ} {h x cap : ℕ} {w : Spot → ℕ} {A : ScanCache}
    (ok : ScanTable g h d w x cap A) (c : ℕ) (hc : c ≤ cap) (y : ℤ) (need : Bool)
    (k : ℕ) (valid : cell g h d y k) :
    offsetScan g h d w x c y need k = A c y need k := by
  induction c generalizing y need k with
  | zero =>
    rw [offsetScan]
    exact ok.done y need k valid
  | succ c ih =>
    induction k with
    | zero =>
      rw [offsetScan,sum_range_zero]
      exact ok.empty c hc y need valid
    | succ k prior =>
      rw [offsetScan,sum_range_succ]
      rw [←ok.step c hc y need k valid]
      congr 1
      · simpa only [offsetScan] using prior (cell_down valid)
      apply sum_congr rfl
      intro z hz
      rw [ih (by omega) _ _ _ (cell_next hz)]

#print axioms ScanTable.reads
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
