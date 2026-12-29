import Uniform2752ReaderFreshSites
import Uniform2752ReaderResidualLaw

/-! Use the tag-2 and tag-3 split in the physical row calculation.
The supplied row and the salt start are read back after installation. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Alias29.Contest Alias29.U2754.Images
open Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Uniform2752.Reader.Cells
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option synthInstance.maxSize 35000
set_option exponentiation.threshold 10000

variable (D : Finset Query) (σ : SecretKey → BitVec 128)
    (sites : ∀ sk a, request (σ sk) a ∈ D) (cover : ∀ sk i, location sk i ∈ D)

abbrev Residue := Rest ↥D

def physicalSplit (sk : SecretKey) (_ : RawTable) :
    (↥D → BitVec 256) ≃ Residue D × Starts × Rows :=
  splitTable (addresses D sk (cover sk))

def concreteRows := putRows D σ sites (Residue D) (physicalSplit D cover)

variable (e : Exterior (Residue D)) (r : Starts) (h : Rows)

theorem concrete_seed (m : Message) :
    let k := e.1
    let a := addresses D k (cover k) (.inl m)
    ((concreteRows D σ sites cover e r h).2.2.1 a).toNat =
      (e.2.2.2.2 m).val * 2^92 + (r m).val :=
  seed_value D e.1 (cover e.1) (σ e.1) (sites e.1) e.2.1 e.2.2.2 r h m

theorem concrete_message (m : Message) (s : Salt) :
    let k := e.1
    let a := addresses D k (cover k) (.inr (m,s))
    ((concreteRows D σ sites cover e r h).2.2.1 a).toFin = h m s :=
  row_value D e.1 (cover e.1) (σ e.1) (sites e.1) e.2.1 e.2.2.2 r h m s

theorem concrete_start (m : Message) :
    let k := e.1
    let a := addresses D k (cover k) (.inl m)
    SaltWire.start ((concreteRows D σ sites cover e r h).2.2.1 a) = r m := by
  dsimp only
  unfold SaltWire.start
  rw [concrete_seed]
  apply ZMod.val_injective
  rw [ZMod.val_natCast]
  have := ZMod.val_lt (r m)
  omega

end
end Uniform2752.Machine.Completion
