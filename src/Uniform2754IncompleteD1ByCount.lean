import Uniform2754IncompleteD1Bill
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
namespace Bill
variable {t q m : ℕ} (p : Bill t q m) (M : ℕ → ℚ≥0)

def piece (L c : ℕ) : ℚ≥0 :=
  if p.explicitForest L then p.priceAt M L c * p.marker M L c else 0

def area (L : ℕ) : ℚ≥0 :=
  if p.explicitForest L then 0 else p.atLength M L

def byCount (c : ℕ) : ℚ≥0 :=
  ∑ s ∈ range (gapLimit q (t+11)), p.piece M (s+1) c

def areaTotal : ℚ≥0 :=
  ∑ s ∈ range (gapLimit q (t+11)), p.area M (s+1)

theorem below (L c : ℕ) (small : c < 2) : p.piece M L c = 0 := by
  unfold piece
  split
  · rw [priceAt,dif_neg (by intro h; exact small.not_ge h.2.2.1),zero_mul]
  rfl

theorem splitLength (lo : 1 ≤ q) (L : ℕ) :
    p.atLength M L = (∑ j ∈ range (q-1), p.piece M L (j+2)) + p.area M L := by
  have a : p.atLength M L = (∑ c ∈ range (q+1), p.piece M L c) + p.area M L := by
    cases e : p.explicitForest L <;> simp [atLength,piece,area,e]
  rw [a,show q+1 = 2+(q-1) by omega,sum_range_add,sum_range_succ,sum_range_succ,
    sum_range_zero,below p M L 0 (by decide),below p M L 1 (by decide),zero_add,zero_add,
    zero_add]
  exact congrArg (· + p.area M L) (sum_congr rfl fun j _ => by rw [Nat.add_comm 2 j])

theorem splitTotal (lo : 1 ≤ q) :
    (∑ s ∈ range (gapLimit q (t+11)), p.atLength M (s+1)) =
    (∑ j ∈ range (q-1), p.byCount M (j+2)) + p.areaTotal M := by
  simp only [splitLength p M lo,sum_add_distrib,byCount,areaTotal]
  rw [sum_comm]

#print axioms splitTotal
end Bill
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
