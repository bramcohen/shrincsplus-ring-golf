import Uniform2752FinalPProductRankCertDefs
import Uniform2752FinalPProductRankCertKCornerGen
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
open Uniform2754.ChainDetailed.Product.CellCommon in
theorem gen_natBank_build_get (f : ℕ → ℕ) :
  ∀ (d base stride n : ℕ),
    (Gen.NatBank.build f d base stride).get n = (NatBank.build f d base stride).get n
 | 0, _, _, _ => rfl
 | d + 1, base, stride, n => by
     simp only [Gen.NatBank.build, NatBank.build, Gen.NatBank.get, NatBank.get,
      gen_natBank_build_get f d]
theorem gen_hatPackedNat (N f : ℕ) : Gen.hatPackedNat N f = hatPackedNat N f := rfl
open Uniform2754.ChainDetailed.Product.CellCommon in
theorem gen_buildHatBank_get (N n : ℕ) :
  (Gen.buildHatBank N).get n = (buildHatBank N).get n := by
 unfold Gen.buildHatBank buildHatBank
 rw [gen_natBank_build_get]
 simp only [gen_hatPackedNat]
theorem gen_g0Row (sh x0 : ℕ) : Gen.g0Row sh x0 = g0Row sh x0 := by
 unfold Gen.g0Row g0Row
 simp only [gen_buildHatBank_get]
theorem gen_cubeAt (sh x0 : ℕ) : Gen.cubeAt sh x0 = cubeAt sh x0 := by
 unfold Gen.cubeAt cubeAt
 simp only [gen_g0Row]
theorem cornersAt_eq_gen (sh x0 : ℕ) : Gen.cornersAt sh x0 = cornersAt sh x0 := by
 unfold Gen.cornersAt cornersAt
 rw [gen_cubeAt]
end Uniform2754.ChainDetailed.Product.RankCert
