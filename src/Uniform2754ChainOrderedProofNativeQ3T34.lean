import Uniform2754ChainOrderedProofNativeRates3c1
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Q3T34
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def S := replay 33 8 1 16 3 Rates3c1.rows
theorem checked (u : ℕ) : S = Census.readySheet 33 8 1 u 3 := by
  rw [S,replayEq,widthEq 33 8 1 16 u 3 (by decide)]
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
theorem keptEq (u : ℕ) : ∀ x ∈ kept, (Census.readySheet 33 8 1 u 3).kept x.1 x.2.1=x.2.2 := by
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
  (false,0,1,0x5516fbf875f680ac508424414c5080000000),
  (false,0,2,0x4734f21d7fa87c916a129b7a2fa8400000000),
  (false,0,3,0x4b7ac56988e318c24c608522b350800000000),
  (false,1,0,0x3f489535f67d73ceb1e6ef2989e8000000000),
  (false,1,1,0x214a3b07bb52a6b3fe43c7edfcf40000000000),
  (false,1,2,0xfd2254d7d9f5cf3ac79bbca627a00000000000)]
theorem other0Eq : ∀ x ∈ other0, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other1 : List (Bool × ℕ × ℕ × ℕ) := [
  (false,2,0,0xfb3c62fad15b4cd8ebc733784000000000000),
  (false,2,1,0x7d9e317d68ada66c75e399bc20000000000000),
  (false,3,0,0x3e568ae8c69a4669796d23a000000000000000),
  (true,0,1,0x8d8087a9736011381336e72ebc00000000),
  (true,0,2,0x29acb421e040e86c21673c9c5e000000000),
  (true,0,3,0x321e7ae5112762eaa72515d0bc000000000)]
theorem other1Eq : ∀ x ∈ other1, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other2 : List (Bool × ℕ × ℕ × ℕ) := [
  (true,1,0,0x7cad15d18d348cd2f2da4740000000000),
  (true,1,1,0x3e568ae8c69a4669796d23a00000000000),
  (true,1,2,0x1f2b4574634d2334bcb691d000000000000),
  (true,2,0,0x0),
  (true,2,1,0x0),
  (true,3,0,0x0)]
theorem other2Eq : ∀ x ∈ other2, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other : List (Bool × ℕ × ℕ × ℕ) := ((other0 ++ other1) ++ other2)
theorem otherEq (u : ℕ) : ∀ x ∈ other, (Census.readySheet 33 8 1 u 3).other x.1 x.2.1 x.2.2.1=x.2.2.2 := by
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
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Q3T34

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Q3T38
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def S := replay 37 9 1 16 3 Rates3c1.rows
theorem checked (u : ℕ) : S = Census.readySheet 37 9 1 u 3 := by
  rw [S,replayEq,widthEq 37 9 1 16 u 3 (by decide)]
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
theorem keptEq (u : ℕ) : ∀ x ∈ kept, (Census.readySheet 37 9 1 u 3).kept x.1 x.2.1=x.2.2 := by
  rw [←checked]
  intro x hx
  simp only [kept,List.mem_append] at hx
  rcases hx with hx | h
  case inr => exact kept1Eq x h
  exact kept0Eq x hx
#print axioms keptEq
def other0 : List (Bool × ℕ × ℕ × ℕ) := [
  (false,0,1,0x49109c6e781b426f758804afd6b16f40000000),
  (false,0,2,0x3d24d45fddbd8e82c2116e0c844277a00000000),
  (false,0,3,0x40d013520b074dbfe25417538b46ef400000000),
  (false,1,0,0x36571d7729de54e52443624b6045a4000000000),
  (false,1,1,0x1c95de44641128ae195fda2abfced20000000000),
  (false,1,2,0xd95c75dca7795394910d892d8116900000000000)]
theorem other0Eq : ∀ x ∈ other0, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other1 : List (Bool × ℕ × ℕ × ℕ) := [
  (false,2,0,0xd7bb307b01fb92cb075310e5bfa000000000000),
  (false,2,1,0x6bdd983d80fdc96583a98872dfd0000000000000),
  (false,3,0,0x358747ae85509c0f769e6f5c9000000000000000),
  (true,0,1,0x798146b900ef28ed61f6b1a45ea600000000),
  (true,0,2,0x23c900644c707e3eb4afe631b7d3000000000),
  (true,0,3,0x2b0946885d6b2c3d6d9bdbac0ba6000000000)]
theorem other1Eq : ∀ x ∈ other1, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other2 : List (Bool × ℕ × ℕ × ℕ) := [
  (true,1,0,0x6b0e8f5d0aa1381eed3cdeb920000000000),
  (true,1,1,0x358747ae85509c0f769e6f5c900000000000),
  (true,1,2,0x1ac3a3d742a84e07bb4f37ae4800000000000),
  (true,2,0,0x0),
  (true,2,1,0x0),
  (true,3,0,0x0)]
theorem other2Eq : ∀ x ∈ other2, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other : List (Bool × ℕ × ℕ × ℕ) := ((other0 ++ other1) ++ other2)
theorem otherEq (u : ℕ) : ∀ x ∈ other, (Census.readySheet 37 9 1 u 3).other x.1 x.2.1 x.2.2.1=x.2.2.2 := by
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
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Q3T38

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Q3T42
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def S := replay 41 10 1 16 3 Rates3c1.rows
theorem checked (u : ℕ) : S = Census.readySheet 41 10 1 u 3 := by
  rw [S,replayEq,widthEq 41 10 1 16 u 3 (by decide)]
def kept : List (Bool × Window × ℕ) := []
theorem keptEq (u : ℕ) : ∀ x ∈ kept, (Census.readySheet 41 10 1 u 3).kept x.1 x.2.1=x.2.2 := by
  simp [kept]
#print axioms keptEq
def other0 : List (Bool × ℕ × ℕ × ℕ) := [
  (false,0,1,0x595fdae58514e3c69effa714977d7ce3fc0000000),
  (false,0,2,0x4acadad50f2a4a9642e4f10cdd5e7da5fe00000000),
  (false,0,3,0x4f47c25ad75dd9c4d80ba8c6eaed4cabfc00000000),
  (false,1,0,0x42785ad0e30f4a25213f14cb15d6bb78c000000000),
  (false,1,1,0x22f75cf1888c5ec2d7bb328eee556bfc60000000000),
  (false,1,2,0x109e16b438c3d289484fc532c575aede300000000000)]
theorem other0Eq : ∀ x ∈ other0, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other1 : List (Bool × ℕ × ℕ × ℕ) := [
  (false,2,0,0x107e30135a40b38b14eabd3c755177e000000000000),
  (false,2,1,0x83f1809ad2059c58a755e9e3aa8bbf0000000000000),
  (false,3,0,0x417a206f626f2b67ad10c4e60203000000000000000),
  (true,0,1,0x94a098e40d80ea21be0d0db54de496200000000),
  (true,0,2,0x2bc5ebaf7883362c508d56f6f9cb231000000000),
  (true,0,3,0x34a48d5c0552b6c122d952a09b69862000000000)]
theorem other1Eq : ∀ x ∈ other1, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other2 : List (Bool × ℕ × ℕ × ℕ) := [
  (true,1,0,0x82f440dec4de56cf5a2189cc04060000000000),
  (true,1,1,0x417a206f626f2b67ad10c4e6020300000000000),
  (true,1,2,0x20bd1037b13795b3d68862730101800000000000),
  (true,2,0,0x0),
  (true,2,1,0x0),
  (true,3,0,0x0)]
theorem other2Eq : ∀ x ∈ other2, S.other x.1 x.2.1 x.2.2.1=x.2.2.2 := by decide +kernel
def other : List (Bool × ℕ × ℕ × ℕ) := ((other0 ++ other1) ++ other2)
theorem otherEq (u : ℕ) : ∀ x ∈ other, (Census.readySheet 41 10 1 u 3).other x.1 x.2.1 x.2.2.1=x.2.2.2 := by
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
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Q3T42
