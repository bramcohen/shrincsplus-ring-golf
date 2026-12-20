import Uniform2754CarrierSlotEnvelope
import Mathlib.Tactic.FieldSimp

/-! Weight a returning mark by 512. The split denominators for one
group then clear against its factorial with a binomial multiplier. -/
namespace Uniform2754.CarrierSlot
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 2200000

structure Ticks where
  plain : ℕ
  used : ℕ

def Matches (u : Rule) (t : ℕ → Ticks) := ∀ j < u.cut,
  (u.rate j).plain = ((t j).plain : ℚ) ∧ (u.rate j).used * 512 = ((t j).used : ℚ)

def pos (i : Index) := i.1 + 8*i.2.1 + 64*i.2.2
def degree (ps : List Part) := pos (marks ps,early ps,returns ps)
def units (ps : List Part) : ℚ := price ps * 512^returns ps
def partPos (p : Part) := pos (p.marks,p.early,p.yes)
def partUnits (p : Part) := p.price * 512^p.yes
def splitPart (r : Rate) (m y : ℕ) : Part := ⟨r,y,m-y⟩
def ticks (t : Ticks) (m y : ℕ) := m.choose y * t.used^y * t.plain^(m-y)

theorem degree_cons (p : Part) (ps : List Part) :
    degree (p::ps) = partPos p + degree ps := by
  simp only [degree,pos,partPos,marks,early,returns,List.map_cons,List.sum_cons]
  omega

theorem units_cons (p : Part) (ps : List Part) :
    units (p::ps) = partUnits p * units ps := by
  simp only [units,price,returns,List.map_cons,List.sum_cons,List.prod_cons,pow_add,partUnits]
  ring

theorem tick_eq {r : Rate} {t : Ticks}
    (plain : r.plain = (t.plain : ℚ)) (used : r.used * 512 = (t.used : ℚ))
    {m y : ℕ} (le : y ≤ m) :
    (m.factorial : ℚ) * partUnits (splitPart r m y) = (ticks t m y : ℚ) := by
  have fy : (y.factorial : ℚ) ≠ 0 := by positivity
  have fn : ((m-y).factorial : ℚ) ≠ 0 := by positivity
  simp only [partUnits,splitPart,Part.price,ticks,plain,Nat.cast_mul,Nat.cast_pow,← used,mul_pow]
  rw [← Nat.choose_mul_factorial_mul_factorial le,Nat.cast_mul,Nat.cast_mul]
  field_simp

def base : ℕ := 2^40
def fraction (w g : ℕ) := min base ((w*base+g-1)/g)

theorem fraction_le (w g : ℕ) (hg : 0 < g) :
    min 1 ((w : ℚ)/g) * base ≤ (fraction w g : ℚ) := by
  rw [fraction,Nat.cast_min]
  apply le_min
  · simpa using mul_le_mul_of_nonneg_right (min_le_left (1 : ℚ) ((w : ℚ)/g)) (Nat.cast_nonneg base)
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  norm_cast
  have div := Nat.div_add_mod (w*base+g-1) g
  have rem := Nat.mod_lt (w*base+g-1) hg
  rw [Nat.mul_comm _ g]
  omega

#print axioms tick_eq
#print axioms fraction_le
end
end Uniform2754.CarrierSlot
