import AlphabetRuns2752
import Std.Tactic
namespace Alias29.Alphabet
set_option maxHeartbeats 50000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 50000
def word (a i : Nat) := (a / 2^(16*i)) % 65536
def digit (x j : Nat) := x / 16^j % 16
def valid (c s x : Nat) :=
  digit x 0 ≤ c ∧ digit x 1 ≤ c ∧ digit x 2 ≤ c ∧ digit x 3 ≤ c ∧
  digit x 0 + digit x 1 + digit x 2 + digit x 3 = s
def validGuard (x : Nat) :=
  digit x 0 ≤ 11 ∧ digit x 1 ≤ 13 ∧ x/256 ≤ 22 ∧
  digit x 0 + digit x 1 + x/256 = 22

def top : Nat := Runs.top
theorem topOK : ∀ i < 255, valid 7 8 (word top i) := by
  unfold valid
  decide +kernel
def second : Nat := Runs.second
theorem secondOK : ∀ i < 255, valid 6 9 (word second i) := by
  unfold valid
  decide +kernel
def middle : Nat := Runs.middle
theorem middleOK : ∀ i < 1445, valid 8 12 (word middle i) := by
  unfold valid
  decide +kernel
def last : Nat := Runs.last
theorem lastOK : ∀ i < 2025, valid 7 12 (word last i) := by
  unfold valid
  decide +kernel
def guard : Nat := Runs.guard
theorem guardOK : ∀ i < 255, validGuard (word guard i) := by
  unfold validGuard
  decide +kernel
theorem total : 8+9+6*12+3*12+22 = 147 ∧
  255*255*1445^6*2025^3*255 = 255^15 := by decide +kernel
#print axioms topOK
#print axioms secondOK
#print axioms total
#print axioms middleOK
#print axioms lastOK
#print axioms guardOK
end Alias29.Alphabet
