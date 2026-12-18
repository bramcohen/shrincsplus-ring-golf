import Uniform2754ChainCompactMixRoute
import Uniform2754SmallBlend
namespace Uniform2754.ChainCompact.End
open Mix Uniform2754.Small
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
set_option exponentiation.threshold 100000

/-- The common multiple of endpoint widths 1 through 9. -/
def F : ℕ := 2520
def line (m w a b : ℕ) :=
  if m=0 ∨ w=0 then F*a else if w=m then F*b else
    (F/m)*((m-w)*a + w*b)

theorem multiple (m : ℕ) (h : m ≤ 9) (hz : m ≠ 0) : F/m*m = F := by
  interval_cases m <;> first | contradiction | decide

theorem line_eq (m w a b : ℕ) (h : m ≤ 9) :
    (line m w a b : ℚ) = F * blend m w (a:ℚ) b := by
  by_cases z : m=0
  · simp [line,blend,z]
  have nz : (m:ℚ) ≠ 0 := by exact_mod_cast z
  by_cases zw : w=0
  · simp [line,blend,zw,z]
  by_cases hi : w=m
  · subst w
    simp [line,blend,z]
  have e : ((F/m:ℕ):ℚ) * m = F := by exact_mod_cast multiple m h z
  simp only [line,z,zw,hi,or_self,if_false,blend,Nat.cast_mul,Nat.cast_add]
  rw [←e]
  field_simp

def used (s : State) := s.k+s.x+s.y+s.h
def endWidth (cap : ℕ) (s : State) := cap-used s
def state4 (s : State) : State := ⟨0,s.k,s.x,s.y,s.h⟩
def boundary (cap : ℕ) (s : State) (high : Bool) := {s with w := if high then endWidth cap s else 0}

/-- The upper page omits zero-width states. Low and high use the same rank
with respective caps n and n-1, so no occupancy prefix sums are needed. -/
def page (cap : ℕ) (s : State) (high : Bool) :=
  if high = true ∧ 0 < endWidth cap s then (cap+4).choose 4 + rank (cap-1) (state4 s)
  else rank cap (state4 s)

theorem rank4_lt (cap : ℕ) (s : State) (h : used s ≤ cap) :
    rank cap (state4 s) < (cap+4).choose 4 := by
  unfold used at h
  have h2 := skip_le 4 cap s.k (by omega)
  have h3 := skip_le 3 (cap-s.k) s.x (by omega)
  have h4 := skip_le 2 (cap-s.k-s.x) s.y (by omega)
  have step (j d : ℕ) : (j+d).choose d ≤ (j+d.succ).choose d.succ := by
    rw [Nat.add_succ,Nat.choose_succ_succ]
    omega
  have k := step (cap-s.k) 3
  have x := step (cap-s.k-s.x) 2
  have y := step (cap-s.k-s.x-s.y) 1
  rw [Nat.choose_one_right] at y
  norm_num only [Nat.succ_eq_add_one, Nat.reduceAdd] at k x y
  have e : skip 5 cap 0 = 0 := by simp [skip]
  simp only [rank,state4,e,Nat.sub_zero,zero_add]
  omega

theorem address_lt (cap : ℕ) (s : State) (high : Bool) (h : used s ≤ cap) :
    page cap s high < (cap+4).choose 4 + (cap-1+4).choose 4 := by
  unfold page
  split
  · rename_i e
    unfold endWidth at e
    have hp : used s ≤ cap-1 := by omega
    exact Nat.add_lt_add_left (rank4_lt (cap-1) s hp) _
  · exact (rank4_lt cap s h).trans_le (Nat.le_add_right _ _)

theorem successor_width (s : State) (cap t l : ℕ) (o : Outcome)
    (h : o.a+o.b ≤ s.k+t+l) (hl : l ≤ s.h) (ok : s.k+t+s.x+s.y+s.h ≤ cap) :
    endWidth cap (Mix.next s t l o) = cap-s.k-s.x-s.y-t-l ∧
    (Mix.next s t l o).w ≤ endWidth cap (Mix.next s t l o) := by
  simp only [endWidth,used,Mix.next]
  omega

#print axioms line_eq
#print axioms address_lt
#print axioms successor_width
end Uniform2754.ChainCompact.End
