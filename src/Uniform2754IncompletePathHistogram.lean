import Alias29Alphabet
namespace Uniform2754.IncompleteHistogram
open Alias29.Alphabet
set_option maxHeartbeats 20000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 50000
set_option Elab.async false

def hits (a t j x : Nat) := if digit (word a x) (t%4) = j then 1 else 0
def total (f : Nat → Nat) (n : Nat) := ((List.range n).map f).sum
def squares (a t n : Nat) := total (fun j => (total (hits a t j) n)^2) 16

def checkFee (a n t u : Nat) := 2*u = n^2 + squares a t n

def topFees : List Nat := [38867, 38872, 38692, 38892]

theorem topFee : ∀ t < 4, checkFee top 255 t (topFees.getD t 0) := by
  unfold checkFee
  decide +kernel

#print axioms topFee

def secondFees : List Nat := [37785, 37798, 37956, 37856]

theorem secondFee : ∀ t < 4, checkFee second 255 t (secondFees.getD t 0) := by
  unfold checkFee
  decide +kernel

#print axioms secondFee

def middleFees : List Nat := [1177906, 1177793, 1177984, 1178084]

theorem middleFee : ∀ t < 4, checkFee middle 1445 t (middleFees.getD t 0) := by
  unfold checkFee
  decide +kernel

#print axioms middleFee

def lastFees : List Nat := [2321480, 2321464, 2321102, 2322120]

theorem lastFee : ∀ t < 4, checkFee last 2025 t (lastFees.getD t 0) := by
  unfold checkFee
  decide +kernel

#print axioms lastFee
end Uniform2754.IncompleteHistogram
