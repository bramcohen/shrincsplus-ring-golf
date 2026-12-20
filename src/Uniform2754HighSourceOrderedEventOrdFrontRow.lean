import Uniform2754HighSourceOrderedEventOrdBellmanBackward

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Price the off-site resolve as neither on the forbidden day. -/
def frontRow (p d : Fin 4) (f b r s : ℚ) :=
  (1-3*f)*b + 2*f*(if d = p then b else r) + f*s

def frontFactor (p d : Fin 4) : ℚ := if d < p then 2046/2045 else 1

theorem factor_ge (p d : Fin 4) : 1 ≤ frontFactor p d := by
  unfold frontFactor
  split <;> norm_num

theorem front_row (k : Fin 3) (t : ℕ) (p d : Fin 4) (b r s : ℚ)
    (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hh : if d = p then r ≤ b else b ≤ r)
    (ha : p ≤ d → b ≤ s) :
    let f := dailyRate k t
    (1-3*f)*b + 2*f*max b r + f*max b s ≤ frontFactor p d * frontRow p d f b r s := by
  have e : max b r = if d = p then b else r := by
    split at hh
    next h => rw [if_pos h,max_eq_left hh]
    next h => rw [if_neg h,max_eq_right hh]
  unfold frontFactor frontRow
  rw [e]
  by_cases h : d < p
  · rw [if_pos h,if_neg h.ne]
    rw [if_neg h.ne] at hh
    dsimp only [dailyRate]
    rcases le_total b s with hl|hl
    · rw [max_eq_right hl]
      split <;> linarith
    rw [max_eq_left hl]
    split <;> linarith
  simp only [if_neg h,one_mul,max_eq_right (ha (le_of_not_gt h)),le_refl]

#print axioms front_row
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
