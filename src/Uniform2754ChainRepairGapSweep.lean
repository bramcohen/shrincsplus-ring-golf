import Uniform2754ChainRepairGapPacketLabels

namespace Uniform2754.Packet.Sweep
open Tape
variable {α : Type}

def low (a : Nat) := a - (a &&& (a-1))

def count (a : Grid) (r : Nat) :=
  if r=0 then a.h+a.gap else
  if low r ≥ (1 <<< a.h) then 0 else
  min r (a.gap+2*low r)

def value (a : Grid) (o : Ops α) (r : Nat) (t : List (List α)) (p : α) (u : Nat) :=
  let x := u+1-a.h
  let f := low x
  let j := if u<a.h then u else if f ≥ 1 <<< a.h then a.h else a.h-1-f.log2
  let b := if u<a.h then 1 <<< (a.h-1-u) else x+2*f
  let q := if b≤r ∨ f≥(1 <<< a.h) then o.zero else
    if a.stop≤b then o.one else
    takeAt o.zero (takeAt [] t (b-r-1)) (count a b - (b-r))
  o.step p q j

def line (a : Grid) (o : Ops α) (init : Nat → α) (r : Nat)
    (t : List (List α)) : Nat → List α
  | 0 => [init r]
  | i+1 =>
    let prev := line a o init r t i
    value a o r t (prev.headD o.zero) (a.high r-(i+1)) :: prev

def table (a : Grid) (o : Ops α) (init : Nat → α) : Nat → List (List α)
  | 0 => []
  | i+1 =>
    let prev := table a o init i
    let r := a.stop-(i+1)
    line a o init r prev (count a r) :: prev

def root (a : Grid) (o : Ops α) (init : Nat → α) :=
  ((table a o init a.stop).headD []).headD o.zero

def scale (x y mask : Nat) (w : List Nat) : Ops Nat where
  zero := 0
  one := 1
  step p q j := p + (((q + ((q * takeAt 0 w j) <<< y)) <<< x) &&& mask)

def tagged (a : Grid) : Ops (Grid.Mark × Nat) where
  zero := (none,0)
  one := (some (a.stop,0),1)
  step p q j := (a.lower p.1 q.1 j,p.2+q.2)

def replay (a : Grid) := root a (tagged a) (fun r => (some (r,a.high r),0))

def packet (a : Grid) (x s d : Nat) (w : List Nat) :=
  root a (scale x (s*x) ((1 <<< ((d+1)*s*x))-1) w) (fun _ => 0)

end Uniform2754.Packet.Sweep
