import Mathlib.Tactic.Eval
import Uniform2752RetainedArithmetic
import Mathlib.Data.Nat.Basic

/-! RetainedContact2752 §5 selection prices. Each ordinary date has ten
26-bit fields, starting with D and O followed by the eight weight classes.
Each numerator is in units of 1/2^25. The packing is checked by
docs/reduction/scripts/RetainedDonor2752.py. Menu and transport bounds
must be proved separately for these numbers. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
set_option autoImplicit false
set_option maxRecDepth 12000

private def donors (e : Nat) :=
  (List.range 72).map fun i =>
    let j := i/2
    let b := decide (i%2 = 1)
    Uniform2752RetainedFeeWord.donorWord (dated e j b) (rates e j b).prices e j b
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
private def words1 : List Nat := eval% donors 1
def donorRow1 (j : Nat) (b : Bool) := words1.getD (2*j+b.toNat) 0
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
private def words2 : List Nat := eval% donors 2
def donorRow2 (j : Nat) (b : Bool) := words2.getD (2*j+b.toNat) 0
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
private def words3 : List Nat := eval% donors 3
def donorRow3 (j : Nat) (b : Bool) := words3.getD (2*j+b.toNat) 0
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
private def words4 : List Nat := eval% donors 4
def donorRow4 (j : Nat) (b : Bool) := words4.getD (2*j+b.toNat) 0
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
private def words5 : List Nat := eval% donors 5
def donorRow5 (j : Nat) (b : Bool) := words5.getD (2*j+b.toNat) 0
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
private def words8 : List Nat := eval% donors 8
def donorRow8 (j : Nat) (b : Bool) := words8.getD (2*j+b.toNat) 0
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
private def words13 : List Nat := eval% donors 13
def donorRow13 (j : Nat) (b : Bool) := words13.getD (2*j+b.toNat) 0
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
private def words20 : List Nat := eval% donors 20
def donorRow20 (j : Nat) (b : Bool) := words20.getD (2*j+b.toNat) 0
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
private def words33 : List Nat := eval% donors 33
def donorRow33 (j : Nat) (b : Bool) := words33.getD (2*j+b.toNat) 0
def donorRow (e j : Nat) (b : Bool) : Nat :=
  if e = 1 then donorRow1 j b else
  if e = 2 then donorRow2 j b else
  if e = 3 then donorRow3 j b else
  if e = 4 then donorRow4 j b else
  if e = 5 then donorRow5 j b else
  if e = 8 then donorRow8 j b else
  if e = 13 then donorRow13 j b else
  if e = 20 then donorRow20 j b else
  if e = 33 then donorRow33 j b else
  0
-- End rows

def donor (e j : Nat) (b : Bool) (s i : Nat) : Nat :=
  (donorRow e j b >>> (26 * (10*s+i))) % 2^26

#print axioms donor
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
