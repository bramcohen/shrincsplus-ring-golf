import Uniform2754HighSourceOrbitRankEnter
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
namespace Digits
variable {X : Type} [Fintype X] (D : Digits X)

def packed (k n h : ℕ) (M : WordMask) :=
  (∑ r ∈ range (k+1),∑ s ∈ range (n+1),
    if r+s=h then difference (fun A =>
      ((k.choose r:ℚ)*D.gone 0 A^(k-r)*D.kept 0 A^r) *
      ((n.choose s:ℚ)*D.arrivalGone M A^(n-s)*D.arrivalKept M A^s)) M
    else 0) / n.factorial

theorem packedEq (k n h : ℕ) (M : WordMask) :
    D.packed k n h M = (D.centered 0).rankCoeff (D.arrived M) k n h M := by
  simp only [packed,rankCoeff,difference,pairPrice,counts,centeredGone,centeredKept,
    arrivalGoneEq,arrivalKeptEq]
theorem exactPacked (k n h : ℕ) (M : WordMask) :
    D.packed k n h M =
      (∑ b : Population _ _ k n,(D.centered 0).rankReceipt (D.arrived M) h M b)/n.factorial := by
  rw [packedEq,exactRank]
theorem packedPos (k n h : ℕ) (M : WordMask) : 0 ≤ D.packed k n h M := by
  rw [packedEq]
  apply nonnegative
#print axioms exactPacked
#print axioms packedPos
end Digits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
