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

def chunkW (w x a n : ℕ) : ℕ := (x >>> (a * w)) % 2^(n * w)

private theorem chunkW_lo (w x a n : ℕ) :
    chunkW w x a n % 2^(n/2 * w) = chunkW w x a (n/2) := by
  unfold chunkW
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.mul_le_mul_right w (Nat.div_le_self n 2)))

private theorem chunkW_hi (w x a n : ℕ) :
    chunkW w x a n / 2^(n/2 * w) = chunkW w x (a + n/2) (n - n/2) := by
  unfold chunkW
  have h : n * w = n/2 * w + (n - n/2) * w := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.div_le_self n 2)]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, h, Nat.pow_add,
    Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.add_mul]

theorem auditChunkJoin {f : ℕ → ℕ} {w d a n x : ℕ} (h : 1 < n)
    (lo : audit f w d a (n/2) (chunkW w x a (n/2)) = true)
    (hi : audit f w d (a + n/2) (n - n/2) (chunkW w x (a + n/2) (n - n/2)) = true) :
    audit f w (d+1) a n (chunkW w x a n) = true := by
  apply auditJoin h
  · rwa [chunkW_lo]
  · rwa [chunkW_hi]

theorem auditOfChunk {f : ℕ → ℕ} {w d n x : ℕ}
    (hx : x >>> (n * w) = 0)
    (h : audit f w d 0 n (chunkW w x 0 n) = true) :
    audit f w d 0 n x = true := by
  have hlt : x < 2^(n * w) := by
    have h1 := Nat.lt_mul_div_succ x (Nat.two_pow_pos (n * w))
    rw [Nat.shiftRight_eq_div_pow] at hx
    rw [hx, Nat.zero_add, Nat.mul_one] at h1
    exact h1
  have hch : chunkW w x 0 n = x := by
    unfold chunkW
    rw [Nat.zero_mul, Nat.shiftRight_zero, Nat.mod_eq_of_lt hlt]
  exact hch ▸ h

#print axioms auditChunkJoin
#print axioms auditOfChunk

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
