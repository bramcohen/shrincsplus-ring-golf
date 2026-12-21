import Std.Tactic

/-! Integer-only evaluator for generated slot checks. The input data
need no algebraic structures or physical history imports. -/
namespace Uniform2754.CarrierSlot.Bare
set_option exponentiation.threshold 2048

abbrev Choice := Nat → Nat → Nat → Option Nat
abbrev Job := Nat × Nat × List Nat

def job (g k : Nat) (ws : List Nat) : Job := (g,min 7 k,ws)

def covered (xs : List Job) (H : Nat) (g : Nat → Nat) (w : Nat → List Nat) : Bool :=
  (List.range (H+1)).all fun a => xs.contains (job (g a) (H-a) (w a))

structure Input where
  q : Nat
  s : Nat
  d : Nat
  policy : Choice

def cut (s d : Nat) := if s+d+1 ≤ 34 then 8 else 7
def goal (s d g a : Nat) := g - a*(2^(d+1)-2^(9-cut s d))
def capacity (u : Input) (j : Nat) := 2^(9-j)-2^(9-cut u.s u.d)

def ready (u : Input) (j g : Nat) :=
  decide (g=0 ∨ j < cut u.s u.d ∧ g ≤ u.q * capacity u j)

def stop (u : Input) (j r g : Nat) :=
  if g=0 then some 0 else if r=0 then some ((u.policy j r g).getD 0) else u.policy j r g

def now (u : Input) (k : Nat) :=
  decide (u.d+1+min k 7+1 ≤ 4 ∨ min k 7 = 0)

def tariff (i k : Nat) : Nat × Nat :=
  if k=0 then (1,if i+1=36 then 2 else 1)
  else (1+2^k,3*2^(k-1+(if i+1≤34 then 0 else if i+1=35 then 1 else 2)))

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

def binom : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,k+1 => binom n k + binom n (k+1)

def add (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => add f n + f n

def term (B : Nat) (u : Input) (k m y : Nat) :=
  let a := y+(m-y)
  let t := tariff (u.s+u.d) k
  binom m y * t.2^y * t.1^(m-y) * B^(a + 8*(if now u k then a else 0) + 64*y)

def value (B : Nat) (u : Input) (k m : Nat) := add (term B u k m) (m+1)

def base := 2^40
def fraction (w g : Nat) := min base ((w*base+g-1)/g)

def packet (B : Nat) (u : Input) (b : Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | l+1,g => if g=0 then base^(l+1) else
      add (fun k => if k < b then 0 else
        fraction (capacity u k) g * value B u k 1 *
          packet B u b l (g-capacity u k)) (cut u.s u.d)

def ordered (B : Nat) (u : Input) : Nat → Nat → Nat → Nat → Nat
  | 0,_,_,_ => 0
  | fuel+1,j,r,g => if ready u j g then
      match stop u j r g with
      | some l => fac r * base^(3-l) * packet B u j l g
      | none => add (fun m => if m=0 ∨ (m-1)*capacity u j < g then
          binom r m * value B u j m *
            ordered B u fuel (if m=r then j else j+1) (r-m) (g-m*capacity u j)
        else 0) (r+1)
    else 0

def cost (B : Nat) (u : Input) (r g : Nat) :=
  (if 0 < g ∧ ¬(ready u 1 g = true ∧ stop u 1 r g = some 0) then
    fac r * base^3 * value B u 0 1 else 0) +
  ordered B u (cut u.s u.d+r+1) 1 r g

def quoteWords (B : Nat) (ws : List Nat) :=
  (ws.map fun w =>
    let j := w/2^27%8
    let e := w/2^21%8
    let l := w/2^24%8
    (w%16384 * 2^(w/16384%128) * (24 * 2^68 * 512^l)) * B^(j+8*e+64*l)).sum

abbrev radix : Nat := 2^224
abbrev half : Nat := 2^223
def repeatWord (B x n : Nat) := ((B^n-1)/(B-1))*x

def test (u : Input) (g k : Nat) (ws : List Nat) :=
  let x := cost radix u 4 g &&& repeatWord (radix^8) (radix^min 8 (k+1)-1) 64
  let y := quoteWords radix ws
  decide (cost 1 u 4 g < half) && decide (quoteWords 1 ws < radix) &&
    (decide (x ≤ y) && ((y-x) &&& repeatWord radix half 512 == 0))

def batch (u : Input) (xs : List Job) := xs.all fun x => test u x.1 x.2.1 x.2.2

def Accepts (u : Input) (g H : Nat) (w : Nat → List Nat) : Prop :=
  ∃ xs, batch u xs = true ∧ covered xs H (goal u.s u.d g) w = true

theorem batch_append {u : Input} {xs ys : List Job}
    (a : batch u xs = true) (b : batch u ys = true) :
    batch u (xs ++ ys) = true := by
  unfold batch at *
  rw [List.all_append,a,b]
  rfl

end Uniform2754.CarrierSlot.Bare
