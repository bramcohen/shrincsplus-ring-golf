import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2020 : List ℤ := eval% Generator.hintUpper 32 1 0 2 0
theorem p2020 : page 2 0 2 0 = v2020 := by decide +kernel
def v2021 : List ℤ := eval% Generator.hintUpper 32 1 0 2 1
theorem p2021 : page 2 0 2 1 = v2021 := by decide +kernel
def v2022 : List ℤ := eval% Generator.hintUpper 32 1 0 2 2
theorem p2022 : page 2 0 2 2 = v2022 := by decide +kernel
def v2023 : List ℤ := eval% Generator.hintUpper 32 1 0 2 3
theorem p2023 : page 2 0 2 3 = v2023 := by decide +kernel
def v2024 : List ℤ := eval% Generator.hintUpper 32 1 0 2 4
theorem p2024 : page 2 0 2 4 = v2024 := by decide +kernel
def v2025 : List ℤ := eval% Generator.hintUpper 32 1 0 2 5
theorem p2025 : page 2 0 2 5 = v2025 := by decide +kernel
def v2026 : List ℤ := eval% Generator.hintUpper 32 1 0 2 6
theorem p2026 : page 2 0 2 6 = v2026 := by decide +kernel
def v2027 : List ℤ := eval% Generator.hintUpper 32 1 0 2 7
theorem p2027 : page 2 0 2 7 = v2027 := by decide +kernel
def a202 : List ℤ := eval% stack 0 [v2020,v2021,v2022,v2023,v2024,v2025,v2026,v2027]
theorem b202 : band 2 0 2 = a202 := by
  change stack 0 [page 2 0 2 0,page 2 0 2 1,page 2 0 2 2,page 2 0 2 3,page 2 0 2 4,page 2 0 2 5,page 2 0 2 6,page 2 0 2 7] = _
  rw [p2020,p2021,p2022,p2023,p2024,p2025,p2026,p2027]
  decide +kernel
#print axioms b202
end Uniform2754.Small.Digits.Upper
