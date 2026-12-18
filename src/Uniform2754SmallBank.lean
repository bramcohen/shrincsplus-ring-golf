import Uniform2754SmallWide
namespace Uniform2754.Small.Packed
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 60000

def skip (u b : ℕ) := if b=0 then 4 else if b=1 then
  (if u=16 then 3 else if u=32 then 2 else 1) else 0

def shape (u b : ℕ) := if b<8 then 4-skip u b else 5
def alphabet (s : ℕ) := if s<4 then 255 else if s=4 then 1445 else 2025
def num (u b : ℕ) := if b=0 then 0 else if b≤2 then u else
  if b=3 then 2*u-1 else if b=4 then 32*u-31 else 1
def den (u b : ℕ) := if b≤2 then u-1 else
  if b=3 then 2*(u-1) else if b=4 then 32*(u-1) else 1

abbrev Low := ℕ → ℕ → ℕ → ℕ → ℕ
abbrev Bank := ℕ → ℕ → ℕ → ℕ

def hist (low : Low) (u b : ℕ) : Mass := fun k m =>
  if k+m ≤ 8 then low (shape u b) k m else
    let hits := 16-2^skip u b
    wide (24*(4-skip u b)-hits) hits k m

def denominator (u b : ℕ) : Denom := fun k m =>
  if k+m ≤ 8 then
    let r := alphabet (shape u b)
    r*(16*r)^k*(32768*r)^m
  else 16^k*32768^m

theorem positive (u b k m : ℕ) : 0 < denominator u b k m := by
  unfold denominator alphabet
  split_ifs <;> positivity

def test (low : Low) (n : ℕ) (v : Bank) (u b : ℕ) : Bool :=
  block n (num u b) (den u b) (hist low u b) (denominator u b) (v u b) (v u (b+1))

def radius (low : Low) (n : ℕ) (v : Bank) (u b : ℕ) :=
  radii n (hist low u b) (denominator u b) (v u (b+1))

def bound (v : Bank) (u b k : ℕ) : ℚ := (v u b k:ℚ) / U0

theorem upper {low : Low} {n u b : ℕ} {v : Bank} (h : test low n v u b = true)
    (k m : ℕ) (hk : k ≤ n) (hm : m ≤ n-k) :
    bill (hist low u b k m) (v u (b+1)) (k+m) (denominator u b k m) U0 ≤ radius low n v u b k m :=
  mass (a:=hist low u b) (d:=denominator u b) (t:=v u (b+1))
    (p:=num u b) (q:=den u b) (T:=v u b) h k hk m hm (positive ..)

def get (z i : ℕ) := (z >>> (256*i)) % 2^256
def base (z m i : ℕ) := (z >>> (192*(9*m+i))) % 2^192

#print axioms upper
end Uniform2754.Small.Packed
