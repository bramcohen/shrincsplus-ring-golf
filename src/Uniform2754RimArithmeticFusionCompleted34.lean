import Uniform2754RimArithmeticEndIntervalChecked
import Uniform2754RimArithmeticFusionLate34TrimTree500At0N184
import Uniform2754RimArithmeticFusionLate34TrimTree501At0N368
import Uniform2754RimArithmeticFusionLate34TrimTree502At0N406
import Uniform2754RimArithmeticFusionLate34TrimTree503At0N426
import Uniform2754RimArithmeticFusionLate34TrimTree511At0N184
import Uniform2754RimArithmeticFusionLate34TrimTree512At0N330
import Uniform2754RimArithmeticFusionLate34TrimTree513At0N346
import Uniform2754RimArithmeticFusionLate34TrimTree523At0N286
import Uniform2754RimArithmeticFusionEarly34TrimTree900At0N184
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
theorem lateProof34 : LateChains 34 1024 Early34.grid :=
  ⟨Late34.TrimTree500At0N184.ready,
   Late34.TrimTree501At0N368.ready,
   Late34.TrimTree502At0N406.ready,
   Late34.TrimTree503At0N426.ready,
   Late34.TrimTree511At0N184.ready,
   Late34.TrimTree512At0N330.ready,
   Late34.TrimTree513At0N346.ready,
   Late34.TrimTree523At0N286.ready⟩
theorem completed34 : MixedUpper ∧ ∀ c h, c < 6 → c+h ≤ 28 → numerator c h = (get (lookup candidate78 c) h : ℤ) :=
  checked34 Early34.TrimTree900At0N184.ready lateProof34
#print axioms completed34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
