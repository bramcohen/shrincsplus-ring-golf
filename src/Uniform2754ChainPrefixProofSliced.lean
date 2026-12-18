import Uniform2754ChainPrefixProofThird
import Uniform2754ChainPrefixProofDoubleFull
import Uniform2754ChainPrefixProofHeadSkip
import Uniform2754ChainPrefixProofLastCoeff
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

open _root_.Alias29 RapidRank
variable (T L : ℕ) (d : Mask) (neg : Bool)







def sliced (c : ℕ) : Library 28 := fun k i e l flag s =>
  if k+e+l≤28 then
    match c with
    | 0 => if i=flag ∧ l=0 then headRate k e i s.val else 0
    | 1 => if l=0 then secondRate k false e i flag s.val - secondRate k true e i flag s.val else 0
    | 2 => Third.grab k e l s.val i flag false - Third.grab k e l s.val i flag true
    | _ => fourth k i flag e l s.val
  else library 28 8 c k i e l flag s

theorem slicedEq (hb : 8 ≤ b.val) (hc : c<4) : library 28 b c = sliced c := by
  funext k i e l flag s
  unfold sliced
  split
  · rename_i h
    interval_cases c
    · exact priceAtHead k hb e l h i flag s
    · exact priceAtSecond k e l i flag hb h s
    · rw [packedLibraryEq 28 hb (by decide : 2<4)]
      simp only [packedLibrary,if_pos h,Third.grabEq k false e l (by omega),
        Third.grabEq k true e l (by omega)]
    · exact priceAtLast b k i flag hb e l h s
  have a : pair b c k e l i flag = pair 8 c k e l i flag := by
    funext q r
    exact sharedBits hb c k _ r i flag q
  simp only [library,a]

#print axioms slicedEq
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix

