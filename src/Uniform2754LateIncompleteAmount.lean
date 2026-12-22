import Uniform2754LateIncompleteDay
import Uniform2754LateProductData

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Finset PooledRows Ordered.Census
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

open _root_.Uniform2754.LateProduct

def degreePrice (n u c d : ℕ) : ℚ :=
  (((price n u c : ℚ) + 1) / 2^192) / ((_root_.Uniform2754.LateProduct.V n u c d : ℚ) / 65536)

def amount (c : ℕ) (x : Cell) (d : ℕ) : ℚ :=
  Load.unitCap x.1 * degreePrice (x.2.val+1) (Event.width x.1) c d

private theorem factorsPositive : ∀ k : Fin 3, ∀ c : Fin 2, ∀ i : Fin 28,
    7 ≤ i.val+1 → ∀ d : Fin 29, d.val ≤ i.val+1 →
      0 < _root_.Uniform2754.LateProduct.V (i.val+1) (Event.width k) c.val d.val := by
  decide +kernel

theorem factorPositive (k : Fin 3) {c n d : ℕ} (hc : c < 2)
    (lo : 7 ≤ n) (hi : n ≤ 28) (hd : d ≤ n) :
    0 < _root_.Uniform2754.LateProduct.V n (Event.width k) c d := by
  obtain _ | n := n
  · omega
  exact factorsPositive k ⟨c,hc⟩ ⟨n,by omega⟩ lo ⟨d,by omega⟩ hd

#print axioms factorPositive
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
