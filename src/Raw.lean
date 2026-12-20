import Coverage
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Rat.Star
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
namespace Short2755.Coverage
open Windows
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 100000

structure Raw where
  muLo : ℚ
  heavyM : ℚ
  muHi : ℚ
  fire : ℚ
  off : ℚ
  path : ℚ → ℚ

def Raw.norm (r : Raw) (l : ℚ) : Inputs :=
  ⟨acc*r.muLo*2^127, acc*r.heavyM*2^127, acc*r.muHi*2^127,
   r.fire*2^127, acc^2*r.off*(2^127)^2, l⟩

def Raw.shift (r : Raw) (D : ℚ) := acc*(r.muLo-r.heavyM)-c+D
def Raw.Bs (r : Raw) (D : ℚ) :=
  c+(acc^2*(r.off+r.muLo^2/10^6)+r.shift D^2)/(4*D)+acc*r.path D+acc*r.muHi

theorem rawBound (w : Row) (t : Inputs) (ht : Valid t (budget w))
    (r : Raw) (l : ℚ) (hf : Fits (r.norm l) t)
    (hp : ∀ d : ℚ, d = opt (r.norm l) (budget w) → 0 < d → acc*r.path (d/2^127)*2^127 ≤ acc*r.heavyM*2^127+l/(4*d)) :
    acc*r.muLo < c ∧ r.heavyM ≤ r.muLo ∧ ∃ D : ℚ, 0 < D ∧ 0 ≤ r.shift D ∧
      2*r.shift D+acc*r.heavyM ≤ 4*D ∧ r.Bs D+r.fire ≤ c+w.excess := by
  obtain ⟨hm,hh,d,heq,hd,hs,hj,hb⟩ := fit _ _ _ hf ht
  have ha : 0 < acc := by decide +kernel
  simp only [Raw.norm,charge,shift,noise,C,budget] at hm hh hs hj hb
  refine ⟨?_,?_,d/2^127,by positivity,?_,?_,?_⟩
  · exact lt_of_mul_lt_mul_right hm (by positivity)
  · exact le_of_mul_le_mul_left (le_of_mul_le_mul_right hh (by positivity)) ha
  · unfold Raw.shift; linarith only [hs]
  · unfold Raw.shift; linarith only [hj]
  · have hp' := hp d heq hd
    unfold Raw.Bs Raw.shift
    field_simp at hp' hb ⊢
    linarith only [hb,mul_le_mul_of_nonneg_right hp' (show (0 : ℚ) ≤ 10^6 by positivity),hp']
#print axioms rawBound
end Short2755.Coverage
