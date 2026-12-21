import Uniform2754CarrierGridRead
import Uniform2754ChainRepairGridRead

/-! Connect the packed subset identities to the physical rank grid. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset
open _root_.Uniform2754.CarrierGrid _root_.Alias29.Radix
open scoped Classical
noncomputable section
namespace Coins.Visits

def packedCells (b : ℕ) (v : Column → ℕ) : Cells := fun i M => unpack (2^b) (v M) i

theorem packed_verify {x : Source} {k d b m : ℕ} {v : Column → ℕ}
    (room : 16*m < 2^b) (fit : ∀ M, low b m (k+d+1) (v M) = true)
    (mass : ∀ S, probe x k d S 1 < 2^b)
    (value : ∀ S, probe x k d S (2^b) = _root_.Uniform2754.CarrierGrid.total v S) :
    VerifyGrid x k d (2^b) (packedCells b v) := by
  intro S
  refine ⟨mass S, fun i hi => ?_⟩
  rw [value S]
  simpa only [packedCells] using read_total room fit S i (Nat.lt_succ_of_le hi)

#print axioms packed_verify
end Coins.Visits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
