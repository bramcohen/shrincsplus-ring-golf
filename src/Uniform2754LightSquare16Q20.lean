import Uniform2754LightFirstLayers16
import Uniform2754LightFirstBasis20

/-! Concrete guard check using the ten accessible layers of each cube. -/
namespace WarmCore.Intake.Light.Stream

def smallSetup20 : Setup :=
  ⟨16,20,firstPair20.1,firstPair20.2,first16,middle16⟩

def row20 (l : Nat) :=
  (List.range (min (20-l) 9 + 1)).all fun i =>
    bankGuard smallSetup20 (rootSlots smallSetup20) l i

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem row20_first : row20 0 = true := by decide +kernel

#print axioms row20_first
end WarmCore.Intake.Light.Stream
