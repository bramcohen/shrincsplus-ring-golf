import Uniform2754IncompleteD1RankTree
import Uniform2754IncompleteD1RankBelow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide.RankColumn
open _root_.Alias29.Alphabet (word)
set_option Elab.async false

def entry (b i : ℕ) :=
  fastBelow b (word (alphabet b) (i/16)) (i%16)

def lookup (x i m : ℕ) := _root_.Uniform2754.SideEval.Wide.digit 12 (i*16+m) x

def tableCheck (b x : ℕ) := audit (entry b) 12 15 0 (wordCount b * 16) x

theorem auditJoin {f : ℕ → ℕ} {w d start n x : ℕ} (h : 1 < n)
    (lo : audit f w d start (n/2) (x%2^(n/2*w)) = true)
    (hi : audit f w d (start+n/2) (n-n/2) (x/2^(n/2*w)) = true) :
    audit f w (d+1) start n x = true := by
  rw [audit, if_neg (Nat.not_le_of_lt h)]
  rw [Bool.and_eq_true]
  exact ⟨lo,hi⟩

theorem lookupEq {b x : ℕ} (ok : tableCheck b x = true)
    (i m : ℕ) (hi : i < wordCount b) (hm : m < 16) :
    lookup x i m = below b (word (alphabet b) i) m := by
  have depth : wordCount b * 16 ≤ 2^15 := by unfold wordCount; split_ifs <;> decide
  have h := auditEq depth (show audit (entry b) 12 15 0 (wordCount b * 16) x = true from ok)
    (i*16+m) (by omega)
  rw [Nat.zero_add,entry,show (i*16+m)/16 = i by omega,
    show (i*16+m)%16 = m by omega,fastBelowEq] at h
  exact h.symm

#print axioms lookupEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
