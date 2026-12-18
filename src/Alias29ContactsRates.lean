import Alias29ContactsReturn
import Alias29ContactsIntervals

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts
set_option maxHeartbeats 500000
set_option maxRecDepth 12000

/-- Gap-two releases carry either a marked rate or a prepaid factor, never both. -/
def credit (wide mark : Bool) : ℕ := if wide && !mark then 2 else 1

/-- Per source position with prescribed outgoing bit, in units of 1/4096. -/
def incomingRate (age slot : ℕ) (mark : Bool) :=
  if age ≤ 1 ∨ (age=2 ∧ slot<2) then 0
  else if age ≤ 3 then (if mark then 4 else 2)
  else 1

/-- Per guard site in units of 1/2048. -/
def terminalRate (age : ℕ) (mark : Bool) :=
  if age ≤ 2 then 0 else if age=3 then (if mark then 8 else 4) else 1

theorem charged : ∀ w m, 1 ≤ credit w m := by decide

theorem incomingCost {n age s t : ℕ} {w m : Bool}
    (hs : s < 4) (ht : t < 4) (time : 1+s+n=4*age+t)
    (lo : 9 ≤ n) (hi : w=false → 10 ≤ n) :
    ceiling (2^n) * 4096 ≤ credit w m * incomingRate age t m * (2*2^n) := by
  have start : 2 ≤ age := by omega
  have live : ¬(age=2 ∧ t<2) := by omega
  rw [incomingRate,if_neg (show ¬(age ≤ 1 ∨ age=2 ∧ t<2) by omega)]
  by_cases young : age ≤ 3
  · rw [if_pos young]
    by_cases good : 10 ≤ n
    · have h := ceilingPower good (by decide)
      cases w <;> cases m <;> norm_num [credit] at * <;> omega
    · have h := ceilingPower lo (by decide)
      cases w <;> cases m <;> norm_num [credit] at * <;> omega
  · rw [if_neg young]
    have h := ceilingPower (show 11 ≤ n by omega) (by decide)
    cases w <;> cases m <;> norm_num [credit] at * <;> omega

theorem terminalCost {n age s : ℕ} {w m : Bool}
    (hs : s < 4) (time : 1+s+n=4*age)
    (lo : 8 ≤ n) (hi : w=false → 9 ≤ n) :
    ceiling (2^n) * 2048 ≤ credit w m * terminalRate age m * 2^n := by
  rw [terminalRate,if_neg (show ¬age ≤ 2 by omega)]
  by_cases young : age=3
  · rw [if_pos young]
    by_cases good : 9 ≤ n
    · have h := ceilingPower good (by decide)
      cases w <;> cases m <;> norm_num [credit] at * <;> omega
    · have h := ceilingPower lo (by decide)
      cases w <;> cases m <;> norm_num [credit] at * <;> omega
  · rw [if_neg young]
    have h := ceilingPower (show 11 ≤ n by omega) (by decide)
    cases w <;> cases m <;> norm_num [credit] at * <;> omega

variable {H : Type} (p : Tapes H) (target : Path)

theorem ordinary {h : H} {a i j n b : ℕ} {wide : Bool}
    (out : Release p target (4*a+i) h wide)
    (back : Used p target (4*b+j) h)
    (hi : i < 4) (hj : j < 4) (gap : 4*a+i+1+n=4*b+j) (mark : Bool) :
    ceiling (2^n)*4096 ≤ credit wide mark * incomingRate (b-a) j mark * (2*2^n) := by
  rw [←gap] at back
  have e := ageOrdinary p target out back
  exact incomingCost hi hj (by omega) e.1 e.2

theorem terminal {h : H} {a i n : ℕ} {wide : Bool}
    (out : Release p target (4*a+i) h wide)
    (back : Support ((p.pos h 44).val - (target.site 44).val : ℤ))
    (hi : i < 4) (gap : 4*a+i+1+n=44) (mark : Bool) :
    ceiling (2^n)*2048 ≤ credit wide mark * terminalRate (11-a) mark * 2^n := by
  rw [←gap] at back
  have e := ageGuard p target out back
  exact terminalCost hi (by omega) e.1 e.2

#print axioms ordinary
#print axioms terminal
end Short2755.Primary.RootGame.Alias29.Reentry
