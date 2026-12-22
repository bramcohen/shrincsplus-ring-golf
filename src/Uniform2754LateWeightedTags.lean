import Uniform2754LateWeightedValid
import Uniform2754LateExactPrefixSignals

/-! A block pays its tariff just once, including an unfinished last block. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


def ticket (r : Row) (H Z : ℚ) (i : ℕ) :=
  if i = 0 then (if r.last%4 = 0 then 1+Z else 1)
  else if i = 1 then (if r.last = r.block then H else 1+H)
  else H

def tags (r : Row) (H Z : ℚ) (flags : ℕ) :=
  let part := fun i => if flags.testBit i then ticket r H Z i else 1
  part 0 * part 1 * part 2 * part 3

def seen (r : Row) (t : ℕ) (s : State) := s.flags.testBit (slot r t)

def setNow (r : Row) (t k : ℕ) (extra fresh : Bool) :=
  t >= r.start && (extra || (t >= r.block && (k != 0 || fresh)))

def updateFee (r : Row) (H Z : ℚ) (t : ℕ) (f on : Bool) :=
  if on && !f then ticket r H Z (slot r t) else 1

variable {r : Row} {t : ℕ} {s : State}

theorem tags_or (r : Row) (H Z : ℚ) (flags i : ℕ) (le : i ≤ 3) :
    tags r H Z (flags ||| 2^i) =
      tags r H Z flags * (if flags.testBit i then 1 else ticket r H Z i) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  simp only [tags,Nat.testBit_or,Nat.testBit_two_pow]
  cases e : flags.testBit i <;> rcases h with rfl|rfl|rfl|rfl <;>
    simp only [e,decide_true,Bool.or_true,if_true,Bool.false_eq_true,if_false] <;> norm_num only [decide_false,Bool.or_false,if_true,if_false,Bool.false_eq_true,one_mul,mul_one] <;> ring

theorem bare_fee (H Z : ℚ) (w : Move) (le : t ≤ r.last) :
    tags r H Z (bare r t s w).flags =
      tags r H Z s.flags *
        updateFee r H Z t (seen r t s) (setNow r t s.center w.extra w.fresh) := by
  change tags _ _ _ (if setNow r t s.center w.extra w.fresh then s.flags ||| 2^(slot r t)
    else s.flags) = _
  unfold updateFee seen
  cases e : setNow r t s.center w.extra w.fresh
  · simp
  · have hi : slot r t ≤ 3 := by unfold slot Row.block; omega
    rw [if_pos rfl,tags_or _ _ _ _ _ hi]
    cases s.flags.testBit (slot r t) <;> simp

theorem seen_next {w : Move} (h : Valid r t s) (g : Reach r t s w) :
    seen r (t+1) (bare r t s w) =
      if t%4 = 3 then false else seen r t s || setNow r t s.center w.extra w.fresh := by
  change seen r (t+1) (target r t s {} w) = _
  by_cases e : t%4 = 3
  · rw [if_pos e]
    exact (h.next g {}).fresh (by omega)
  · have same : slot r (t+1) = slot r t := by unfold slot Row.block; omega
    rw [if_neg e]
    apply Bool.eq_iff_iff.mpr
    simp [seen,same,flag_update,signal,setNow]

#print axioms bare_fee
#print axioms seen_next
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
