import Uniform2754ChainCompactMixRoute
import Uniform2754SmallBlend
namespace Uniform2754.ChainCompact.End
open Mix Uniform2754.Small
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
set_option exponentiation.threshold 100000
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
def page (cap : ℕ) (s : State) (high : Bool) :=
 if high = true ∧ 0 < endWidth cap s then (cap+4).choose 4 + rank (cap-1) (state4 s)
 else rank cap (state4 s)
#print axioms line_eq
end Uniform2754.ChainCompact.End
