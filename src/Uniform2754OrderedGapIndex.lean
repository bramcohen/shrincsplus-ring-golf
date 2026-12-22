import Uniform2754OrderedGapBook
namespace Alias29.PairLite.Book

def late (ny t v : Nat) :=
  if ny < t then 0 else rounded (Nat.mul v (choose ny t)) (128^t)

def early (u b k ny : Nat) (i : Bool) (a c p t : Nat) :=
  if min 1 (k+p+t)=a then late ny t (endAt u b c k p t i) else 0

def terminal (u b k ny : Nat) (i : Bool) (c r p : Nat) :=
  if p ≤ r then late ny (r-p) (endAt u b c k p (r-p) i) else 0

def lane (u b k ny : Nat) (i : Bool) (r p : Nat) (out hit : Bool) (s : Nat) :=
  if p ≤ r then late ny (r-p) (whole u b k p (r-p) i out hit s) else 0

def offset (k r : Nat) := r*(4*k+2*r+4)

def port (k r s : Nat) (out hit : Bool) :=
  offset k r + 4*s + 2*out.toNat + hit.toNat

def last (k r c : Nat) := offset k r + 4*(k+r+1) + (c-2)

def locate (k j : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => if offset k (r+1) ≤ j then r+1 else locate k j r

def item (u b k ny : Nat) (i : Bool) (m p j : Nat) :=
  let r := locate k j m
  let l := j-offset k r
  if l < 4*(k+r+1) then
    lane u b k ny i r p (decide (l%4 ≥ 2)) (decide (l%2=1)) (l/4)
  else terminal u b k ny i (2+(l-4*(k+r+1))) r p

end Alias29.PairLite.Book
