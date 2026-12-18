import Uniform2754ChainPrefixProofShortFold
import Alias29ContactsPairProjectFast
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF
variable (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask) (t : Quad) (R : ℕ)

def clipped (t : Quad) : Quad := fun i => if i.val ≤ c then t i else cap b.val + 1

theorem clippedTest (a : Fin (radix b.val)) (x : Masks.Mask) :
    clipped b c (testRank b.val a x) = testShort b c a x := by
  funext i
  by_cases hi : i.val ≤ c <;> simp [clipped,testShort,testRank,hi]

def oneRank (d : Mask) (neg : Bool) (s : Quad) (x : Masks.Mask) : ℤ :=
  ((sideWeight neg (orientInt (fixedMask c d) x) * ((if m.Nonempty then 1 else 4) *
    groupedTerm b c u k p m (clipped b c s) R) : ℕ):ℤ)

theorem signedProject (d : Mask) (neg : Bool) (G : ℕ → ℕ → ℕ → ℕ → ℤ)
    (h : ∀ s : Quad, (∀ i,s i ≤ cap b.val+1) →
      oneRank b c u k p m R d neg s (markSlot b.val s) = G (s 0) (s 1) (s 2) (s 3)) :
    (signedTerm b c u k p m R d neg : ℤ) = projectTotal b.val G := by
  rw [←projectBounded b.val _ G h]
  simp only [signedTerm,Nat.cast_sum,oneRank,clippedTest]

#print axioms signedProject
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
