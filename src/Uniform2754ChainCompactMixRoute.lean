import Uniform2754ChainCompactCell
namespace Uniform2754.ChainCompact.Mix
open Cell
set_option maxHeartbeats 700000
set_option maxRecDepth 24000
set_option exponentiation.threshold 100000
structure State where
 k : ℕ
 x : ℕ
 y : ℕ
 h : ℕ
 w : ℕ
 deriving DecidableEq
def count (s : State) := s.k + s.x + s.y + s.h + s.w
def skip (d n a : ℕ) := (n+d).choose d - (n-a+d).choose d
def rank (n : ℕ) (s : State) :=
 skip 5 n s.k + skip 4 (n-s.k) s.x + skip 3 (n-s.k-s.x) s.y +
 skip 2 (n-s.k-s.x-s.y) s.h + s.w
structure Outcome where
 a : ℕ
 b : ℕ
 raw : ℕ
def next (s : State) (t l : ℕ) (o : Outcome) : State :=
 ⟨s.k+t+l-o.a-o.b,s.y+o.b,o.a,s.x,s.h-l⟩
theorem next_count (s : State) (t l : ℕ) (o : Outcome) (hl : l ≤ s.h)
  (ho : o.a + o.b ≤ s.k+t+l) :
  count (next s t l o) = s.k + t + s.x + s.y + s.h := by
 simp only [count,next]
 omega
def checkList (es : List Entry) : Bool := es.all ok && decide (es.length ≤ 65536)
def fast (es : List Entry) (i : ℕ) :=
 if checkList es then fieldAt 480 (batch es) i else total es i
theorem fast_eq (es : List Entry) (i : ℕ) (hi : i < 66) : fast es i = total es i := by
 unfold fast
 split
 · rename_i h
   simp only [checkList,Bool.and_eq_true,decide_eq_true_eq] at h
   rw [fieldAt_eq]
   exact batch_read _ h.1 h.2 _ hi
 · rfl
#print axioms fast_eq
end Uniform2754.ChainCompact.Mix
