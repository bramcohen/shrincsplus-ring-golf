import Uniform2754ChainOrderedProofNativeRates3c3
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Q3T36
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def S := Rates3c3.direct 35 8 16 3 Block5N3.table 3
theorem checked (u : ℕ) (ok : Agrees Block5N3.table 3 16 8) : S = Census.readySheet 35 8 3 u 3 := by
  rw [S,Rates3c3.directEq 35 8 16 3 ok (by decide),widthEq 35 8 3 16 u 3 (by decide)]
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
theorem keptEq (u : ℕ) (ok : Agrees Block5N3.table 3 16 8) : ∀ x ∈ kept, (Census.readySheet 35 8 3 u 3).kept x.1 x.2.1=x.2.2 := by
  rw [←checked u ok]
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
  (false,0,1,0x290ef35ab5a59d2a610781c550cc0000000),
  (false,0,2,0xc5d2e183e07dff1daea0215b06600000000),
  (false,0,3,0xf657386120341722f6d734120cc00000000),
  (false,1,0,0x9b3fabb17b2efcb2e1efa65e0a0ae00000000),
  (false,1,1,0x69d6731eda366052e16ceae054857000000000),
  (false,1,2,0x26cfeaec5ecbbf2cb87be9978282b8000000000)]
theorem other0Eq : ∀ x ∈ other0, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other1 : List (Bool × ℕ × ℕ × ℕ) := [
  (false,2,0,0x10aeb290a27e3a7f170df6eb16c900000000000),
  (false,2,1,0x8575948513f1d3f8b86fb758b64800000000000),
  (false,3,0,0xc8c94ab971f29439d3e7aa39d00000000000000),
  (true,0,1,0x6ffae7fcf895ed524ccecafb00000000),
  (true,0,2,0x37fd73fe7c4af6a92667657d800000000),
  (true,0,3,0x6ffae7fcf895ed524ccecafb000000000)]
theorem other1Eq : ∀ x ∈ other1, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other2 : List (Bool × ℕ × ℕ × ℕ) := [
  (true,1,0,0x2d7c0fe05e2afeefbeaca2e2d000000000),
  (true,1,1,0x16be07f02f157f77df56517168000000000),
  (true,1,2,0xb5f03f8178abfbbefab28b8b40000000000),
  (true,2,0,0x0),
  (true,2,1,0x0),
  (true,3,0,0x0)]
theorem other2Eq : ∀ x ∈ other2, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other : List (Bool × ℕ × ℕ × ℕ) := ((other0 ++ other1) ++ other2)
theorem otherEq (u : ℕ) (ok : Agrees Block5N3.table 3 16 8) : ∀ x ∈ other, (Census.readySheet 35 8 3 u 3).other x.1 x.2.1 x.2.2.1=x.2.2.2 := by
  rw [←checked u ok]
  intro x hx
  simp only [other,List.mem_append] at hx
  rcases hx with hx | h
  case inr => exact other2Eq x h
  rcases hx with hx | h
  case inr => exact other1Eq x h
  exact other0Eq x hx
#print axioms otherEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Q3T36

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Q3T40
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def S := Rates3c3.direct 39 9 16 3 Block5N3.table 3
theorem checked (u : ℕ) (ok : Agrees Block5N3.table 3 16 8) : S = Census.readySheet 39 9 3 u 3 := by
  rw [S,Rates3c3.directEq 39 9 16 3 ok (by decide),widthEq 39 9 3 16 u 3 (by decide)]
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
theorem keptEq (u : ℕ) (ok : Agrees Block5N3.table 3 16 8) : ∀ x ∈ kept, (Census.readySheet 39 9 3 u 3).kept x.1 x.2.1=x.2.2 := by
  rw [←checked u ok]
  intro x hx
  simp only [kept,List.mem_append] at hx
  rcases hx with hx | h
  case inr => exact kept1Eq x h
  exact kept0Eq x hx
#print axioms keptEq
def other0 : List (Bool × ℕ × ℕ × ℕ) := [
  (false,0,1,0x43a9e9b2d963e4bf013665182b5b80000000),
  (false,0,2,0x14602d2d310e4eb1bdac381262adc00000000),
  (false,0,3,0x195f7627d4cf500a9c9076751d5b800000000),
  (false,1,0,0xffd9104ec8ac606c05166daab7382c00000000),
  (false,1,1,0xae6b4ef4dd22595edf03454246cc16000000000),
  (false,1,2,0x3ff64413b22b181b01459b6aadce0b0000000000)]
theorem other0Eq : ∀ x ∈ other0, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other1 : List (Bool × ℕ × ℕ × ℕ) := [
  (false,2,0,0x1b7e0e209d07f8dac3433e1eff52a00000000000),
  (false,2,1,0xdbf07104e83fc6d61a19f0f7fa95000000000000),
  (false,3,0,0x14ae4acd7f16880ffb6808ab9b200000000000000),
  (true,0,1,0xb88ab25e9f9fa02a715fb43be00000000),
  (true,0,2,0x5c45592f4fcfd01538afda1df000000000),
  (true,0,3,0xb88ab25e9f9fa02a715fb43be000000000)]
theorem other1Eq : ∀ x ∈ other1, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other2 : List (Bool × ℕ × ℕ × ℕ) := [
  (true,1,0,0x4af5441df5f27f43fb09b39852000000000),
  (true,1,1,0x257aa20efaf93fa1fd84d9cc290000000000),
  (true,1,2,0x12bd51077d7c9fd0fec26ce61480000000000),
  (true,2,0,0x0),
  (true,2,1,0x0),
  (true,3,0,0x0)]
theorem other2Eq : ∀ x ∈ other2, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other : List (Bool × ℕ × ℕ × ℕ) := ((other0 ++ other1) ++ other2)
theorem otherEq (u : ℕ) (ok : Agrees Block5N3.table 3 16 8) : ∀ x ∈ other, (Census.readySheet 39 9 3 u 3).other x.1 x.2.1 x.2.2.1=x.2.2.2 := by
  rw [←checked u ok]
  intro x hx
  simp only [other,List.mem_append] at hx
  rcases hx with hx | h
  case inr => exact other2Eq x h
  rcases hx with hx | h
  case inr => exact other1Eq x h
  exact other0Eq x hx
#print axioms otherEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Q3T40

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Q3T44
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def S := Rates3c3.direct 43 10 16 3 Block5N3.table 3
theorem checked (u : ℕ) (ok : Agrees Block5N3.table 3 16 8) : S = Census.readySheet 43 10 3 u 3 := by
  rw [S,Rates3c3.directEq 43 10 16 3 ok (by decide),widthEq 43 10 3 16 u 3 (by decide)]
def kept : List (Bool × Window × ℕ) := []
theorem keptEq (u : ℕ) (ok : Agrees Block5N3.table 3 16 8) : ∀ x ∈ kept, (Census.readySheet 43 10 3 u 3).kept x.1 x.2.1=x.2.2 := by
  simp [kept]
#print axioms keptEq
def other0 : List (Bool × ℕ × ℕ × ℕ) := [
  (false,0,1,0x52c482cd90d2c201c77cc2c50e2e6e6c0000000),
  (false,0,2,0x18ec8815e87d9d3d1f9749f9db49ff3600000000),
  (false,0,3,0x1f0960f3f5a4a3e3a8267932f23bbe6c00000000),
  (false,1,0,0x138f5521f8b9763166eb8d3d176b5dc53e00000000),
  (false,1,1,0xd55a600e2e9e94c1418f4cc3293841a9f000000000),
  (false,1,2,0x4e3d5487e2e5d8c59bae34f45dad7714f8000000000)]
theorem other0Eq : ∀ x ∈ other0, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other1 : List (Bool × ℕ × ℕ × ℕ) := [
  (false,2,0,0x21a11713216739b7a96479e35b64ab8100000000000),
  (false,2,1,0x10d08b8990b39cdbd4b23cf1adb255c0800000000000),
  (false,3,0,0x194c15952942bf0a56399409330db500000000000000),
  (true,0,1,0xe1bc369e480f0f0f14614109342300000000),
  (true,0,2,0x70de1b4f240787878a30a0849a11800000000),
  (true,0,3,0xe1bc369e480f0f0f146141093423000000000)]
theorem other1Eq : ∀ x ∈ other1, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other2 : List (Bool × ℕ × ℕ × ℕ) := [
  (true,1,0,0x5bb0b1de56dba0550be7c0ba4f3c5000000000),
  (true,1,1,0x2dd858ef2b6dd02a85f3e05d279e28000000000),
  (true,1,2,0x16ec2c7795b6e81542f9f02e93cf140000000000),
  (true,2,0,0x0),
  (true,2,1,0x0),
  (true,3,0,0x0)]
theorem other2Eq : ∀ x ∈ other2, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other : List (Bool × ℕ × ℕ × ℕ) := ((other0 ++ other1) ++ other2)
theorem otherEq (u : ℕ) (ok : Agrees Block5N3.table 3 16 8) : ∀ x ∈ other, (Census.readySheet 43 10 3 u 3).other x.1 x.2.1 x.2.2.1=x.2.2.2 := by
  rw [←checked u ok]
  intro x hx
  simp only [other,List.mem_append] at hx
  rcases hx with hx | h
  case inr => exact other2Eq x h
  rcases hx with hx | h
  case inr => exact other1Eq x h
  exact other0Eq x hx
#print axioms otherEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Q3T44
