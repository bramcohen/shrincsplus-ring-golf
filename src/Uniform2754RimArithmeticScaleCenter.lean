import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticScaleAvoid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open GuardPack
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
def centerRows : List (ℕ × ℕ) := eval% (guardRanks.map fun g => (g.w, packed g))
theorem centerRows_eq : (guardRanks.map fun g => (g.w,packed g)) = centerRows := by decide +kernel
def centerValues : List ℤ := eval% ((List.range 79).map fun c => (centerRows.map (weigh c)).sum * 1020^(78-c))
private def checked (c : ℕ) : Bool :=
  decide ((centerRows.map (weigh c)).sum * 1020^(78-c) = centerValues[c]?.getD 0)
private theorem chunk0 : (List.range' 0 8).all checked = true := by decide +kernel
private theorem chunk8 : (List.range' 8 8).all checked = true := by decide +kernel
private theorem chunk16 : (List.range' 16 8).all checked = true := by decide +kernel
private theorem chunk24 : (List.range' 24 8).all checked = true := by decide +kernel
private theorem chunk32 : (List.range' 32 8).all checked = true := by decide +kernel
private theorem chunk40 : (List.range' 40 8).all checked = true := by decide +kernel
private theorem chunk48 : (List.range' 48 8).all checked = true := by decide +kernel
private theorem chunk56 : (List.range' 56 8).all checked = true := by decide +kernel
private theorem chunk64 : (List.range' 64 8).all checked = true := by decide +kernel
private theorem chunk72 : (List.range' 72 7).all checked = true := by decide +kernel
theorem centerGuard_eq (c : ℕ) (hc : c ≤ 78) : centerGuard c = centerValues[c]?.getD 0 := by
  rw [packed_eq,centerRows_eq]
  have h : checked c = true := by
    by_cases h : c < 8
    · exact List.all_eq_true.mp chunk0 c (List.mem_range'.mpr ⟨c-0,by omega,by omega⟩)
    by_cases h : c < 16
    · exact List.all_eq_true.mp chunk8 c (List.mem_range'.mpr ⟨c-8,by omega,by omega⟩)
    by_cases h : c < 24
    · exact List.all_eq_true.mp chunk16 c (List.mem_range'.mpr ⟨c-16,by omega,by omega⟩)
    by_cases h : c < 32
    · exact List.all_eq_true.mp chunk24 c (List.mem_range'.mpr ⟨c-24,by omega,by omega⟩)
    by_cases h : c < 40
    · exact List.all_eq_true.mp chunk32 c (List.mem_range'.mpr ⟨c-32,by omega,by omega⟩)
    by_cases h : c < 48
    · exact List.all_eq_true.mp chunk40 c (List.mem_range'.mpr ⟨c-40,by omega,by omega⟩)
    by_cases h : c < 56
    · exact List.all_eq_true.mp chunk48 c (List.mem_range'.mpr ⟨c-48,by omega,by omega⟩)
    by_cases h : c < 64
    · exact List.all_eq_true.mp chunk56 c (List.mem_range'.mpr ⟨c-56,by omega,by omega⟩)
    by_cases h : c < 72
    · exact List.all_eq_true.mp chunk64 c (List.mem_range'.mpr ⟨c-64,by omega,by omega⟩)
    by_cases h : c < 79
    · exact List.all_eq_true.mp chunk72 c (List.mem_range'.mpr ⟨c-72,by omega,by omega⟩)
    omega
  exact of_decide_eq_true h
#print axioms centerGuard_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
