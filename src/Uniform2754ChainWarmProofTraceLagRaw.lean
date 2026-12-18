import Uniform2754ChainWarmProofTraceLight
namespace WarmCore.Intake.Light.Lag

structure Point where
  k : Nat
  i : Nat
  g : Nat
  c : Nat
  F : Nat
  G : Nat
  C : Nat
  deriving DecidableEq

def Point.read (s : Point) (W : Occupancy) := W s.k s.i s.g s.c s.F s.G s.C

def row (q k i : Nat) (W : Occupancy) :=
  (List.range (q-k-i+1)).flatMap fun g =>
    (List.range (q-k-i-g+1)).flatMap fun c =>
      (List.range (min i 1+1)).flatMap fun F =>
        (List.range (min g 1+1)).flatMap fun G =>
          (List.range (min c 1+1)).filterMap fun C =>
            let s := Point.mk k i g c F G C
            let n := s.read W
            if n = 0 then none else some (s,n)

def records (q : Nat) (W : Occupancy) :=
  (List.range (q+1)).flatMap fun k =>
    (List.range (q-k+1)).flatMap fun i => row q k i W

def total (q : Nat) (W : Occupancy) :=
  (List.range (q+1)).map fun k =>
    ((List.range (q-k+1)).map fun i => ((row q k i W).map Prod.snd).sum).sum

def count (q : Nat) (W : Occupancy) :=
  (List.range (q+1)).map fun k =>
    ((List.range (q-k+1)).map fun i => (row q k i W).length).sum
