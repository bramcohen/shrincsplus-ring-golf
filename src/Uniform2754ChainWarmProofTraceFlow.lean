import Uniform2754ChainWarmProofTraceAgeIntake

namespace WarmCore.Intake.Flow
open Token
set_option exponentiation.threshold 65536

def atNat (n : Nat) (f : Nat → Nat) :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

theorem atNat_eq (n : Nat) (f : Nat → Nat) : atNat n f = f n := by cases n <;> rfl

def memo (r : Bank) : Bank := fun l i g F G =>
  atNat l fun l => atNat i fun i => atNat g fun g =>
  atNat F fun F => atNat G fun G => r l i g F G

theorem memo_eq (r : Bank) : memo r = r := by
  funext l i g F G
  simp only [memo,atNat_eq]

def aged (W : Occupancy) (q a b : Nat) :=
  memo fun k i g F G => foldAge W q a b large k i g F G

def sample (W : Occupancy) (q a b : Nat) : Samples := fun k i g F G m =>
  let d := a^(q-(k+i+g))
  (Bits.part 1024 (aged W q a b k i g F G) m + (d-1))/d

theorem sample_eq (W : Occupancy) (q a b : Nat) : sample W q a b = cells W q a b := by
  funext k i g F G m
  simp only [sample,cells,aged,memo_eq]

def price (V : Samples) (B : Cube) : Bank := memo fun l i g F G =>
  Packet.fee l (dot l (entries V l i g F G) (B l))

def enough (V : Samples) (A : Cube) (l i g F G : Nat) :=
  decide (dot l (entries V l i g F G) (A l) + 2^500 ≤ large)

theorem paid (V : Samples) (A B : Cube) (l i g F G : Nat) (h : enough V A l i g F G = true) :
    row V A B (price V B) l i g F G = true := by
  unfold enough at h
  unfold row pass price
  rw [memo_eq]
  simp only [h,beq_self_eq_true,Bool.and_self]

def trim (cut : Nat) (R : Bank) : Occupancy := fun k i g c F G C =>
  let x := read R k i g c F G C
  if x < cut then 0 else x

def start (r : Nat → Nat → Nat → Nat) (u q early late : Nat) : Occupancy :=
  fun k i g c F G C =>
    if g != 0 || c != 0 || G != 0 || C != 0 || k+i == 0 then 0 else
    let w := comb q (k+i) * (u-1)^(q-(k+i))
    let d := u^q*2^500
    let x := (w*r (k+i) k F * 2^192 + (d-1))/d
    if w < early || x < late then 0 else x
