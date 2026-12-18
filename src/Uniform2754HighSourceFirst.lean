import Uniform2754HighSourceTop
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

/-- In-place descending updates read the previous degree before it is
    overwritten. The two phases have multipliers 2 and 1. -/
def applySlots (a : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => f
  | n+1 => fun j => applySlots a f n j + applySlots a f n (j-1) * j * a

def zeroRow (j : ℕ) := if j = 0 then 1 else 0

theorem fallUpdate (n j : ℕ) :
    (n+1).descFactorial (j+1) = n.descFactorial (j+1) + n.descFactorial j * (j+1) := by
  rw [Nat.succ_descFactorial_succ,Nat.descFactorial_succ]
  by_cases h : j≤n
  · calc
      _ = (n-j+(j+1))*n.descFactorial j := by rw [show n-j+(j+1)=n+1 by omega]
      _ = _ := by ring
  simp [Nat.descFactorial_of_lt (not_le.mp h)]

theorem centeredSlots (c j : ℕ) : applySlots 2 zeroRow c j = c.descFactorial j * 2^j := by
  induction c generalizing j with
  | zero => cases j <;> simp [zeroRow,applySlots]
  | succ c ih =>
    cases j with
    | zero => simp [applySlots,ih]
    | succ j =>
      simp only [applySlots,ih,Nat.add_sub_cancel,fallUpdate,pow_succ]
      ring

theorem allCentered (c j : ℕ) : markerRow c c j = c.descFactorial j * 2^j := by
  unfold markerRow
  rw [sum_eq_single j]
  · simp
  · intro h hh ne
    have h1 := mem_range.mp hh
    rw [Nat.descFactorial_of_lt (show c-c < j-h by omega)]
    ring
  · simp

theorem unmarkedUpdate (c n j : ℕ) :
    markerRow (c+(n+1)) c (j+1) =
      markerRow (c+n) c (j+1) + markerRow (c+n) c j * (j+1) := by
  simp only [markerRow,Nat.add_sub_cancel_left,sum_mul]
  rw [sum_range_succ _ (j+1),sum_range_succ _ (j+1)]
  rw [add_right_comm _ _ (∑ _ ∈ range (j+1), _)]
  simp only [Nat.sub_self,Nat.descFactorial_zero]
  congr 1
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro h hh
  have a := mem_range.mp hh
  rw [show j+1-h=j-h+1 by omega,fallUpdate]
  have e := Nat.choose_mul_succ_eq j h
  rw [show j+1-h=j-h+1 by omega] at e
  have z := congrArg (fun t => t*(c.descFactorial h * n.descFactorial (j-h) * 2^h)) e
  ring_nf at z ⊢ <;> omega

theorem firstRow (c n j : ℕ) :
    applySlots 1 (applySlots 2 zeroRow c) n j = markerRow (c+n) c j := by
  induction n generalizing j with
  | zero => rw [applySlots,Nat.add_zero,allCentered,centeredSlots]
  | succ n ih =>
    cases j with
    | zero => simp [applySlots,ih,markerRow]
    | succ j => simp only [applySlots,ih,Nat.add_sub_cancel,mul_one,unmarkedUpdate]

def lowPower (c : ℕ) := ∑ i ∈ range 8, topHist i * priorCount topHist i ^ c
def firstReplay (u q j : ℕ) := ∑ c ∈ range (q+1),
  q.choose c * (u-1)^(q-c) * lowPower c * 510^(q-c) *
    applySlots 1 (applySlots 2 zeroRow c) (q-c) j

theorem replayEq (u q j : ℕ) :
    firstReplay u q j = initialClosed topHist 8 u q j := by
  rw [←initialEq,initialNumerator,topTotal]
  unfold splitMoment
  simp only [mul_sum]
  rw [sum_comm (s:=range 8)]
  apply sum_congr rfl
  intro c hc
  have h := Nat.lt_succ_iff.mp (mem_range.mp hc)
  rw [firstRow,Nat.add_sub_of_le h,lowPower,mul_sum,sum_mul,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_pow]
  norm_num
  ring

#print axioms replayEq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
