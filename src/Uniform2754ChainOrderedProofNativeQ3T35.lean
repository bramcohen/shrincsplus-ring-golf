import Uniform2754ChainOrderedProofNativeRates3c2
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Q3T35
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def S := replay 34 8 2 16 3 Rates3c2.rows
theorem checked (u : ℕ) : S = Census.readySheet 34 8 2 u 3 := by
  rw [S,replayEq,widthEq 34 8 2 16 u 3 (by decide)]
def kept0 : List (Bool × Window × ℕ) := [
  (false,⟨0,1,0,0,0,0,0⟩,0x0),
  (false,⟨0,1,0,1,0,0,0⟩,0x0),
  (false,⟨0,1,0,1,0,0,2⟩,0x0),
  (false,⟨0,1,0,2,0,0,0⟩,0x0),
  (false,⟨0,1,0,2,0,0,2⟩,0x0),
  (false,⟨0,1,1,0,0,0,0⟩,0x0)]
theorem kept0Eq : ∀ x ∈ kept0, S.kept x.1 x.2.1=x.2.2 := by decide +kernel
def kept1 : List (Bool × Window × ℕ) := [
  (false,⟨0,1,1,0,0,2,0⟩,0x0),
  (false,⟨0,1,1,1,0,0,0⟩,0x0),
  (false,⟨0,1,1,1,0,0,2⟩,0x0),
  (false,⟨0,1,1,1,0,2,0⟩,0x0),
  (false,⟨0,1,2,0,0,0,0⟩,0x0),
  (false,⟨0,1,2,0,0,2,0⟩,0x0)]
theorem kept1Eq : ∀ x ∈ kept1, S.kept x.1 x.2.1=x.2.2 := by decide +kernel
def kept2 : List (Bool × Window × ℕ) := [
  (false,⟨0,2,0,0,0,0,0⟩,0x0),
  (false,⟨0,2,0,0,2,0,0⟩,0x0),
  (false,⟨0,2,0,1,0,0,0⟩,0x0),
  (false,⟨0,2,0,1,2,0,0⟩,0x0),
  (false,⟨0,2,1,0,0,0,0⟩,0x0),
  (false,⟨0,2,1,0,0,2,0⟩,0x0)]
theorem kept2Eq : ∀ x ∈ kept2, S.kept x.1 x.2.1=x.2.2 := by decide +kernel
def kept3 : List (Bool × Window × ℕ) := [
  (false,⟨0,2,1,0,2,0,0⟩,0x0),
  (false,⟨0,2,1,0,2,2,0⟩,0x0),
  (false,⟨0,3,0,0,0,0,0⟩,0x0),
  (false,⟨0,3,0,0,2,0,0⟩,0x0),
  (false,⟨1,0,0,0,0,0,0⟩,0x0),
  (false,⟨1,0,0,1,0,0,0⟩,0x0)]
theorem kept3Eq : ∀ x ∈ kept3, S.kept x.1 x.2.1=x.2.2 := by decide +kernel
def kept4 : List (Bool × Window × ℕ) := [
  (false,⟨1,0,0,1,0,0,2⟩,0x0),
  (false,⟨1,0,0,2,0,0,0⟩,0x0),
  (false,⟨1,0,0,2,0,0,2⟩,0x0),
  (false,⟨1,0,1,0,0,0,0⟩,0x0),
  (false,⟨1,0,1,0,0,2,0⟩,0x0),
  (false,⟨1,0,1,1,0,0,0⟩,0x0)]
theorem kept4Eq : ∀ x ∈ kept4, S.kept x.1 x.2.1=x.2.2 := by decide +kernel
def kept5 : List (Bool × Window × ℕ) := [
  (false,⟨1,0,1,1,0,0,2⟩,0x0),
  (false,⟨1,0,1,1,0,2,0⟩,0x0),
  (false,⟨1,0,2,0,0,0,0⟩,0x0),
  (false,⟨1,0,2,0,0,2,0⟩,0x0),
  (false,⟨1,1,0,0,0,0,0⟩,0x0),
  (false,⟨1,1,0,0,2,0,0⟩,0x0)]
theorem kept5Eq : ∀ x ∈ kept5, S.kept x.1 x.2.1=x.2.2 := by decide +kernel
def kept6 : List (Bool × Window × ℕ) := [
  (false,⟨1,1,0,1,0,0,0⟩,0x0),
  (false,⟨1,1,0,1,2,0,0⟩,0x0),
  (false,⟨1,1,1,0,0,0,0⟩,0x0),
  (false,⟨1,1,1,0,0,2,0⟩,0x0),
  (false,⟨1,1,1,0,2,0,0⟩,0x0),
  (false,⟨1,1,1,0,2,2,0⟩,0x0)]
theorem kept6Eq : ∀ x ∈ kept6, S.kept x.1 x.2.1=x.2.2 := by decide +kernel
def kept7 : List (Bool × Window × ℕ) := [
  (false,⟨1,2,0,0,0,0,0⟩,0x0),
  (false,⟨1,2,0,0,2,0,0⟩,0x0),
  (false,⟨2,0,0,0,0,0,0⟩,0x0),
  (false,⟨2,0,0,1,0,0,0⟩,0x0),
  (false,⟨2,0,1,0,0,0,0⟩,0x0),
  (false,⟨2,0,1,0,0,2,0⟩,0x0)]
theorem kept7Eq : ∀ x ∈ kept7, S.kept x.1 x.2.1=x.2.2 := by decide +kernel
def kept8 : List (Bool × Window × ℕ) := [
  (false,⟨2,1,0,0,0,0,0⟩,0x0),
  (false,⟨2,1,0,0,2,0,0⟩,0x0),
  (false,⟨3,0,0,0,0,0,0⟩,0x0),
  (true,⟨0,1,0,0,0,0,0⟩,0x0),
  (true,⟨0,1,0,0,2,0,0⟩,0x0),
  (true,⟨0,1,0,1,0,0,0⟩,0x0)]
theorem kept8Eq : ∀ x ∈ kept8, S.kept x.1 x.2.1=x.2.2 := by decide +kernel
def kept9 : List (Bool × Window × ℕ) := [
  (true,⟨0,1,0,1,0,0,2⟩,0x0),
  (true,⟨0,1,0,1,2,0,0⟩,0x0),
  (true,⟨0,1,0,1,2,0,2⟩,0x0),
  (true,⟨0,1,0,2,0,0,0⟩,0x0),
  (true,⟨0,1,0,2,0,0,2⟩,0x0),
  (true,⟨0,1,0,2,2,0,0⟩,0x0)]
theorem kept9Eq : ∀ x ∈ kept9, S.kept x.1 x.2.1=x.2.2 := by decide +kernel
def kept10 : List (Bool × Window × ℕ) := [
  (true,⟨0,1,0,2,2,0,2⟩,0x0),
  (true,⟨0,1,1,0,0,0,0⟩,0x0),
  (true,⟨0,1,1,0,0,2,0⟩,0x0),
  (true,⟨0,1,1,0,2,0,0⟩,0x0),
  (true,⟨0,1,1,0,2,2,0⟩,0x0),
  (true,⟨0,1,1,1,0,0,0⟩,0x0)]
theorem kept10Eq : ∀ x ∈ kept10, S.kept x.1 x.2.1=x.2.2 := by decide +kernel
def kept11 : List (Bool × Window × ℕ) := [
  (true,⟨0,1,1,1,0,0,2⟩,0x0),
  (true,⟨0,1,1,1,0,2,0⟩,0x0),
  (true,⟨0,1,1,1,2,0,0⟩,0x0),
  (true,⟨0,1,1,1,2,0,2⟩,0x0),
  (true,⟨0,1,1,1,2,2,0⟩,0x0),
  (true,⟨0,1,2,0,0,0,0⟩,0x0)]
theorem kept11Eq : ∀ x ∈ kept11, S.kept x.1 x.2.1=x.2.2 := by decide +kernel
def kept12 : List (Bool × Window × ℕ) := [
  (true,⟨0,1,2,0,0,2,0⟩,0x0),
  (true,⟨0,1,2,0,2,0,0⟩,0x0),
  (true,⟨0,1,2,0,2,2,0⟩,0x0),
  (true,⟨0,2,0,0,0,0,0⟩,0x0),
  (true,⟨0,2,0,0,2,0,0⟩,0x0),
  (true,⟨0,2,0,1,0,0,0⟩,0x0)]
theorem kept12Eq : ∀ x ∈ kept12, S.kept x.1 x.2.1=x.2.2 := by decide +kernel
def kept13 : List (Bool × Window × ℕ) := [
  (true,⟨0,2,0,1,2,0,0⟩,0x0),
  (true,⟨0,2,1,0,0,0,0⟩,0x0),
  (true,⟨0,2,1,0,0,2,0⟩,0x0),
  (true,⟨0,2,1,0,2,0,0⟩,0x0),
  (true,⟨0,2,1,0,2,2,0⟩,0x0),
  (true,⟨0,3,0,0,0,0,0⟩,0x0)]
theorem kept13Eq : ∀ x ∈ kept13, S.kept x.1 x.2.1=x.2.2 := by decide +kernel
def kept14 : List (Bool × Window × ℕ) := [
  (true,⟨0,3,0,0,2,0,0⟩,0x0),
  (true,⟨1,0,0,0,0,0,0⟩,0x0),
  (true,⟨1,0,0,1,0,0,0⟩,0x0),
  (true,⟨1,0,0,1,0,0,2⟩,0x0),
  (true,⟨1,0,0,2,0,0,0⟩,0x0),
  (true,⟨1,0,0,2,0,0,2⟩,0x0)]
theorem kept14Eq : ∀ x ∈ kept14, S.kept x.1 x.2.1=x.2.2 := by decide +kernel
def kept15 : List (Bool × Window × ℕ) := [
  (true,⟨1,0,1,0,0,0,0⟩,0x0),
  (true,⟨1,0,1,0,0,2,0⟩,0x0),
  (true,⟨1,0,1,1,0,0,0⟩,0x0),
  (true,⟨1,0,1,1,0,0,2⟩,0x0),
  (true,⟨1,0,1,1,0,2,0⟩,0x0),
  (true,⟨1,0,2,0,0,0,0⟩,0x0)]
theorem kept15Eq : ∀ x ∈ kept15, S.kept x.1 x.2.1=x.2.2 := by decide +kernel
def kept16 : List (Bool × Window × ℕ) := [
  (true,⟨1,0,2,0,0,2,0⟩,0x0),
  (true,⟨1,1,0,0,0,0,0⟩,0x0),
  (true,⟨1,1,0,0,2,0,0⟩,0x0),
  (true,⟨1,1,0,1,0,0,0⟩,0x0),
  (true,⟨1,1,0,1,2,0,0⟩,0x0),
  (true,⟨1,1,1,0,0,0,0⟩,0x0)]
theorem kept16Eq : ∀ x ∈ kept16, S.kept x.1 x.2.1=x.2.2 := by decide +kernel
def kept17 : List (Bool × Window × ℕ) := [
  (true,⟨1,1,1,0,0,2,0⟩,0x0),
  (true,⟨1,1,1,0,2,0,0⟩,0x0),
  (true,⟨1,1,1,0,2,2,0⟩,0x0),
  (true,⟨1,2,0,0,0,0,0⟩,0x0),
  (true,⟨1,2,0,0,2,0,0⟩,0x0),
  (true,⟨2,0,0,0,0,0,0⟩,0x0)]
theorem kept17Eq : ∀ x ∈ kept17, S.kept x.1 x.2.1=x.2.2 := by decide +kernel
def kept18 : List (Bool × Window × ℕ) := [
  (true,⟨2,0,0,1,0,0,0⟩,0x0),
  (true,⟨2,0,1,0,0,0,0⟩,0x0),
  (true,⟨2,0,1,0,0,2,0⟩,0x0),
  (true,⟨2,1,0,0,0,0,0⟩,0x0),
  (true,⟨2,1,0,0,2,0,0⟩,0x0),
  (true,⟨3,0,0,0,0,0,0⟩,0x0)]
theorem kept18Eq : ∀ x ∈ kept18, S.kept x.1 x.2.1=x.2.2 := by decide +kernel
def kept : List (Bool × Window × ℕ) := ((((((((((((((((((kept0 ++ kept1) ++ kept2) ++ kept3) ++ kept4) ++ kept5) ++ kept6) ++ kept7) ++ kept8) ++ kept9) ++ kept10) ++ kept11) ++ kept12) ++ kept13) ++ kept14) ++ kept15) ++ kept16) ++ kept17) ++ kept18)
theorem keptEq (u : ℕ) : ∀ x ∈ kept, (Census.readySheet 34 8 2 u 3).kept x.1 x.2.1=x.2.2 := by
  rw [←checked]
  intro x hx
  simp only [kept,List.mem_append] at hx
  rcases hx with hx | h
  case inr => exact kept18Eq x h
  rcases hx with hx | h
  case inr => exact kept17Eq x h
  rcases hx with hx | h
  case inr => exact kept16Eq x h
  rcases hx with hx | h
  case inr => exact kept15Eq x h
  rcases hx with hx | h
  case inr => exact kept14Eq x h
  rcases hx with hx | h
  case inr => exact kept13Eq x h
  rcases hx with hx | h
  case inr => exact kept12Eq x h
  rcases hx with hx | h
  case inr => exact kept11Eq x h
  rcases hx with hx | h
  case inr => exact kept10Eq x h
  rcases hx with hx | h
  case inr => exact kept9Eq x h
  rcases hx with hx | h
  case inr => exact kept8Eq x h
  rcases hx with hx | h
  case inr => exact kept7Eq x h
  rcases hx with hx | h
  case inr => exact kept6Eq x h
  rcases hx with hx | h
  case inr => exact kept5Eq x h
  rcases hx with hx | h
  case inr => exact kept4Eq x h
  rcases hx with hx | h
  case inr => exact kept3Eq x h
  rcases hx with hx | h
  case inr => exact kept2Eq x h
  rcases hx with hx | h
  case inr => exact kept1Eq x h
  exact kept0Eq x hx
#print axioms keptEq
def other0 : List (Bool × ℕ × ℕ × ℕ) := [
  (false,0,1,0x8a84bf5639befd92080427bd0ccd0000000),
  (false,0,2,0x28cd4134c65ef553cb2a512cda6680000000),
  (false,0,3,0x3114a8bdbc2b046ac314e86a14cd00000000),
  (false,1,0,0x52bfb35f087a8217efe113a630f1000000000),
  (false,1,1,0x32ed4e1f02167dac0eaa500b40788000000000),
  (false,1,2,0x14afecd7c21ea085fbf844e98c3c40000000000)]
theorem other0Eq : ∀ x ∈ other0, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other1 : List (Bool × ℕ × ℕ × ℕ) := [
  (false,2,0,0x5213174434a024193508296cae800000000000),
  (false,2,1,0x29098ba21a50120c9a8414b6574000000000000),
  (false,3,0,0x2813789198751dfacbf21ab7000000000000000),
  (true,0,1,0xa7de15eae12fb08fc1d1390100000000),
  (true,0,2,0x53ef0af57097d847e0e89c80800000000),
  (true,0,3,0xa7de15eae12fb08fc1d13901000000000)]
theorem other1Eq : ∀ x ∈ other1, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other2 : List (Bool × ℕ × ℕ × ℕ) := [
  (true,1,0,0x1250ecb020322d9fed429eaf8000000000),
  (true,1,1,0x9287658101916cff6a14f57c0000000000),
  (true,1,2,0x4943b2c080c8b67fb50a7abe00000000000),
  (true,2,0,0x0),
  (true,2,1,0x0),
  (true,3,0,0x0)]
theorem other2Eq : ∀ x ∈ other2, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other : List (Bool × ℕ × ℕ × ℕ) := ((other0 ++ other1) ++ other2)
theorem otherEq (u : ℕ) : ∀ x ∈ other, (Census.readySheet 34 8 2 u 3).other x.1 x.2.1 x.2.2.1=x.2.2.2 := by
  rw [←checked]
  intro x hx
  simp only [other,List.mem_append] at hx
  rcases hx with hx | h
  case inr => exact other2Eq x h
  rcases hx with hx | h
  case inr => exact other1Eq x h
  exact other0Eq x hx
#print axioms otherEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Q3T35

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Q3T39
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def S := replay 38 9 2 16 3 Rates3c2.rows
theorem checked (u : ℕ) : S = Census.readySheet 38 9 2 u 3 := by
  rw [S,replayEq,widthEq 38 9 2 16 u 3 (by decide)]
def kept0 : List (Bool × Window × ℕ) := [
  (false,⟨0,0,1,0,0,0,0⟩,0x0),
  (false,⟨0,0,1,1,0,0,0⟩,0x0),
  (false,⟨0,0,2,0,0,0,0⟩,0x0),
  (false,⟨0,1,1,0,0,0,0⟩,0x0),
  (false,⟨0,1,1,1,2,0,0⟩,0x0),
  (false,⟨1,0,1,0,0,0,0⟩,0x0)]
theorem kept0Eq : ∀ x ∈ kept0, S.kept x.1 x.2.1=x.2.2 := by decide +kernel
def kept1 : List (Bool × Window × ℕ) := [
  (false,⟨1,0,1,1,0,0,0⟩,0x0),
  (true,⟨0,1,1,0,0,0,0⟩,0x0),
  (true,⟨0,1,1,1,0,0,0⟩,0x0),
  (true,⟨0,1,1,1,2,0,0⟩,0x0),
  (true,⟨1,0,1,0,0,0,0⟩,0x0),
  (true,⟨1,0,1,1,0,0,0⟩,0x0)]
theorem kept1Eq : ∀ x ∈ kept1, S.kept x.1 x.2.1=x.2.2 := by decide +kernel
def kept : List (Bool × Window × ℕ) := (kept0 ++ kept1)
theorem keptEq (u : ℕ) : ∀ x ∈ kept, (Census.readySheet 38 9 2 u 3).kept x.1 x.2.1=x.2.2 := by
  rw [←checked]
  intro x hx
  simp only [kept,List.mem_append] at hx
  rcases hx with hx | h
  case inr => exact kept1Eq x h
  exact kept0Eq x hx
#print axioms keptEq
def other0 : List (Bool × ℕ × ℕ × ℕ) := [
  (false,0,1,0x365a4cc536f48808f96335cf7584ea0000000),
  (false,0,2,0x100292499d78c642202a5c9a46aa7500000000),
  (false,0,3,0x1342322d865d8f13d6959692e414ea00000000),
  (false,1,0,0x20782fdf7c705e3c7d2b6de9438172000000000),
  (false,1,1,0x13fba7da3f8fe3b27eb28f8c6890b90000000000),
  (false,1,2,0x81e0bf7df1c178f1f4adb7a50e05c80000000000)]
theorem other0Eq : ∀ x ∈ other0, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other1 : List (Bool × ℕ × ℕ × ℕ) := [
  (false,2,0,0x203475149ac5d449f9c55cf0d785000000000000),
  (false,2,1,0x101a3a8a4d62ea24fce2ae786bc28000000000000),
  (false,3,0,0xfb9ac291a45b3fc113c77645e000000000000000),
  (true,0,1,0x41de6dac2d24ac6547d1df9a9200000000),
  (true,0,2,0x20ef36d616925632a3e8efcd49000000000),
  (true,0,3,0x41de6dac2d24ac6547d1df9a92000000000)]
theorem other1Eq : ∀ x ∈ other1, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other2 : List (Bool × ℕ × ℕ × ℕ) := [
  (true,1,0,0x72fde442f4a1cf52a9a3474170000000000),
  (true,1,1,0x397ef2217a50e7a954d1a3a0b80000000000),
  (true,1,2,0x1cbf7910bd2873d4aa68d1d05c00000000000),
  (true,2,0,0x0),
  (true,2,1,0x0),
  (true,3,0,0x0)]
theorem other2Eq : ∀ x ∈ other2, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other : List (Bool × ℕ × ℕ × ℕ) := ((other0 ++ other1) ++ other2)
theorem otherEq (u : ℕ) : ∀ x ∈ other, (Census.readySheet 38 9 2 u 3).other x.1 x.2.1 x.2.2.1=x.2.2.2 := by
  rw [←checked]
  intro x hx
  simp only [other,List.mem_append] at hx
  rcases hx with hx | h
  case inr => exact other2Eq x h
  rcases hx with hx | h
  case inr => exact other1Eq x h
  exact other0Eq x hx
#print axioms otherEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Q3T39

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Q3T43
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def S := replay 42 10 2 16 3 Rates3c2.rows
theorem checked (u : ℕ) : S = Census.readySheet 42 10 2 u 3 := by
  rw [S,replayEq,widthEq 42 10 2 16 u 3 (by decide)]
def kept : List (Bool × Window × ℕ) := []
theorem keptEq (u : ℕ) : ∀ x ∈ kept, (Census.readySheet 42 10 2 u 3).kept x.1 x.2.1=x.2.2 := by
  simp [kept]
#print axioms keptEq
def other0 : List (Bool × ℕ × ℕ × ℕ) := [
  (false,0,1,0x427c401cfd50a94c5a260575b1d6a8be10000000),
  (false,0,2,0x13957467e1ee918c7c79b8adbd8f869f080000000),
  (false,0,3,0x178eb6ecc79b1f8de5fb1cba37486b3e100000000),
  (false,1,0,0x27b7a23ab3daf9eafbeaa76404f1b1a15000000000),
  (false,1,1,0x1871929168b2e7b30e7434bd046ed550a8000000000),
  (false,1,2,0x9ede88eacf6be7abefaa9d9013c6c68540000000000)]
theorem other0Eq : ∀ x ∈ other0, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other1 : List (Bool × ℕ × ℕ × ℕ) := [
  (false,2,0,0x2764c912245f693315e49131596b858800000000000),
  (false,2,1,0x13b26489122fb4998af24898acb5c2c4000000000000),
  (false,3,0,0x133c4884a0c9485766e9981447733000000000000000),
  (true,0,1,0x509275d82a8f724519d0f3954f86500000000),
  (true,0,2,0x28493aec1547b9228ce879caa7c32800000000),
  (true,0,3,0x509275d82a8f724519d0f3954f865000000000)]
theorem other1Eq : ∀ x ∈ other1, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other2 : List (Bool × ℕ × ℕ × ℕ) := [
  (true,1,0,0x8ca904da70007162569504f3edbd8000000000),
  (true,1,1,0x4654826d380038b12b4a8279f6dec0000000000),
  (true,1,2,0x232a41369c001c5895a5413cfb6f600000000000),
  (true,2,0,0x0),
  (true,2,1,0x0),
  (true,3,0,0x0)]
theorem other2Eq : ∀ x ∈ other2, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other : List (Bool × ℕ × ℕ × ℕ) := ((other0 ++ other1) ++ other2)
theorem otherEq (u : ℕ) : ∀ x ∈ other, (Census.readySheet 42 10 2 u 3).other x.1 x.2.1 x.2.2.1=x.2.2.2 := by
  rw [←checked]
  intro x hx
  simp only [other,List.mem_append] at hx
  rcases hx with hx | h
  case inr => exact other2Eq x h
  rcases hx with hx | h
  case inr => exact other1Eq x h
  exact other0Eq x hx
#print axioms otherEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Q3T43
