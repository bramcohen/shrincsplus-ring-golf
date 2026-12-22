import Alias29FastRows

/-! Standalone arithmetic for checking repeated rank rows. -/
namespace Uniform2754.RankRaw
open Alias29.FastRows Alias29.Alphabet
abbrev Digits := Fin 4 → Nat

structure Book where
  size : Nat
  indices : Nat
  words : Nat
  tape : Nat

def index (P : Book) (y : Nat) := (P.indices >>> (12*y)) % 4096
def digits (P : Book) (i : Nat) : Digits :=
  fun a => (P.words >>> (16*i+4*a.val)) % 16
def histogram (P : Book) (j : Nat) :=
  acc (fun y => 4096 ^ index P y) (radix j)

def target (j m y : Nat) (a : Fin 4) :=
  if (m >>> a.val) % 2 = 1 then digit (word (lookup j) y) a.val else cap j + 1

def Covers (P : Book) (j m : Nat) :=
  ∀ y < radix j, index P y < P.size ∧
    ∀ a, digits P (index P y) a = target j m y a

def term (fn : Nat → Nat → Nat → Nat → Nat → Nat) (j : Nat) (t : Digits) (lo hi visit weight : Nat) : Nat :=
  let atPos := fun a : Fin 4 => if lo ≤ a.val ∧ a.val < hi then t a else cap j + 1
  let val := fn j (atPos 0) (atPos 1) (atPos 2) (atPos 3)
  let q := cap j + 1
  let ready := if visit=0 then q ≤ t 0 else if visit=1 then q ≤ t 1 else
    if visit=2 then q ≤ t 2 else if visit=3 then q ≤ t 3 else True
  have : Decidable ready := by unfold ready; split <;> repeat' first | infer_instance | split
  (if ready then val else 0) * weight

def sideWith (fn : Nat → Nat → Nat → Nat → Nat → Nat) (j : Nat) (t : Digits) : Bool → Bool → Nat
  | true, true => term fn j t 0 4 4 1
  | true, false =>
    [term fn j t 0 0 0 8, term fn j t 0 1 1 4, term fn j t 0 2 2 2, term fn j t 0 3 3 1].sum
  | false, true =>
    [term fn j t 1 4 4 1, term fn j t 2 4 4 2, term fn j t 3 4 4 4, term fn j t 4 4 4 8].sum
  | false, false =>
    [term fn j t 0 0 0 8, term fn j t 0 0 1 8, term fn j t 0 0 2 8, term fn j t 0 0 3 8,
     term fn j t 0 1 4 8, term fn j t 1 2 4 8, term fn j t 2 3 4 8, term fn j t 3 4 4 8,
     term fn j t 1 1 1 4, term fn j t 1 2 2 2, term fn j t 1 3 3 1, term fn j t 2 2 2 4,
     term fn j t 2 3 3 2, term fn j t 3 3 3 4].sum

def side := sideWith cnt

def amount (T i : Nat) := (T >>> (96*i)) % 4096

def rates (T i : Nat) (c s : Bool) :=
  (T >>> (96*i+12+(if c then 0 else 42)+(if s then 21 else 0))) % 2097152

def Matches (P : Book) (j : Nat) :=
  ∀ i < P.size, amount P.tape i = (histogram P j >>> (12*i)) % 4096 ∧
    ∀ c s, rates P.tape i c s = side j (digits P i) c s

def calculate (P : Book) (u v R : Nat) :=
  acc (fun i =>
    let a := rates P.tape i
    amount P.tape i * ((a true false + a true true * R)^u *
      (a false false + a false true * R)^v)) P.size

end Uniform2754.RankRaw
