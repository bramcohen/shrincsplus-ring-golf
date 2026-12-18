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

/-- Number of tuples preceding one coordinate of a weak composition. -/
def skip (d n a : ℕ) := (n+d).choose d - (n-a+d).choose d
def rank (n : ℕ) (s : State) :=
  skip 5 n s.k + skip 4 (n-s.k) s.x + skip 3 (n-s.k-s.x) s.y +
  skip 2 (n-s.k-s.x-s.y) s.h + s.w

theorem skip_le (d n a : ℕ) (h : a ≤ n) :
    skip d n a + (n-a+d).choose d = (n+d).choose d := by
  exact Nat.sub_add_cancel (Nat.choose_le_choose d (by omega))

theorem rank_lt (n : ℕ) (s : State) (h : count s ≤ n) : rank n s < (n+5).choose 5 := by
  unfold count at h
  have h1 := skip_le 5 n s.k (by omega)
  have h2 := skip_le 4 (n-s.k) s.x (by omega)
  have h3 := skip_le 3 (n-s.k-s.x) s.y (by omega)
  have h4 := skip_le 2 (n-s.k-s.x-s.y) s.h (by omega)
  have step (j d : ℕ) : (j+d).choose d ≤ (j+d.succ).choose d.succ := by
    rw [Nat.add_succ, Nat.choose_succ_succ]
    omega
  have k := step (n-s.k) 4
  have x := step (n-s.k-s.x) 3
  have y := step (n-s.k-s.x-s.y) 2
  have z := step (n-s.k-s.x-s.y-s.h) 1
  rw [Nat.choose_one_right] at z
  norm_num only [Nat.succ_eq_add_one, Nat.reduceAdd] at k x y z
  unfold rank
  omega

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

/-- Each tag block comes from a single depth, population and width. The cap
is min(population, frontier). The occupancy bit is separate from the tag. -/
structure Prices where
  cap : ℕ
  tags : ℕ → ℕ
  shape : ℕ → ℕ → ℕ

def tag (b : Prices) (s : State) := b.tags (rank b.cap s) % 2^52
def shape (b : Prices) (s : State) := b.shape s.k (slot (tag b s))
def atLane (b : Prices) (s : State) := value 20 (shape b s) (tag b s)
def present (b : Prices) (s : State) : Bool :=
  decide (count s ≤ b.cap ∧ 2^52 ≤ b.tags (rank b.cap s))

/-- t,l are physical activations. In particular the synthetic W profile never
changes l from 0 to 1. -/
def entry (b : Prices) (s : State) (t l : ℕ) (o : Outcome) : Entry :=
  let z := next s t l o
  ⟨t+l,1,o.raw,tag b z,shape b z⟩

theorem pay (b : Prices) (s : State) (t l : ℕ) (o : Outcome) (i : ℕ) :
    rawValue (entry b s t l o) i = atLane b (next s t l o) i := rfl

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

/-- Scalar spill in units of 1/100^lim. The raw mass includes the 2048 factor.
The exponent uses d=111/100, giving λ=d². -/
def debit (s : State) (l : ℕ) (o : Outcome) :=
  2*(s.x+s.y+o.a+o.b) + (s.h-l)
def rawMass (o : Outcome) := mass ⟨0,1,o.raw,0,0⟩
def spill (T : ℕ → ℕ) (lim : ℕ) (s : State) (t l : ℕ) (o : Outcome) :=
  let e := debit s l o
  rawMass o * T (next s t l o).k * 111^e * 100^(lim-e)

theorem spill_value (T : ℕ → ℕ) (lim : ℕ) (s : State) (t l : ℕ) (o : Outcome)
    (h : debit s l o ≤ lim) :
    (spill T lim s t l o : ℚ) / 100^lim =
    rawMass o * (T (next s t l o).k : ℚ) * ((111:ℚ)/100)^debit s l o := by
  simp only [spill, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_pow]
  conv_lhs => rhs; rw [← Nat.sub_add_cancel h]
  rw [pow_add]
  field_simp

#print axioms fast_eq
#print axioms spill_value
end Uniform2754.ChainCompact.Mix
