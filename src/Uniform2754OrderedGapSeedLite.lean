import Uniform2754OrderedGapFastPack
namespace Alias29.PairLite.Seed
open Replay

def allN (p : Nat → Bool) :=
  Nat.rec (motive := fun _ => Bool) true (fun i acc => acc && p i)

def bits (v p : Nat) := Oriented.digit v 104 p

def copies (n c : Nat) := (((2^256)^n-1)/(2^256-1))*c

def sendRow (n u cut k mask L : Nat) :=
  let v := bits (initial u n cut k) 0
  (Oriented.digit (v * 2^68) 192 0 * L) &&& (mask &&& copies (Book.offset k 1) (2^232-1))

def testRow (k X row : Nat) :=
  let N := 4*(k+1)
  let flags := copies N (2^255)
  let tgt := fastPack 256 (fun d => bits row d * 2^129) N
  Nat.beq ((flags + tgt - (X &&& ((1 <<< (256*N))-1))) &&& flags) flags

def batch (n u cut : Nat) (keep mask rows L : Nat → Nat) :=
  allN (fun k => if keep k = 0 then true else
    testRow k (sendRow n u cut k (mask k) (L k)) (rows k)) (cut+1)

def label (k p : Nat) :=
  p/4 + 64*(k-p/4) + 4096*(p%2) + 8192*((p%4)/2)

def lookupRow (k row table size : Nat) (cell : Nat → Nat) :=
  allN (fun p =>
    let v := bits row p
    let i := Oriented.digit table 12 p
    let x := cell i
    if v=0 then true else
      Nat.ble (i+1) size && Nat.beq (x >>> 110) (label k p) && Nat.ble v (bits x 0)) (4*(k+1))

def attach (cut : Nat) (keep rows lookup : Nat → Nat) (size : Nat) (cell : Nat → Nat) :=
  allN (fun k => if keep k = 0 then true else lookupRow k (rows k) (lookup k) size cell)
    (cut+1)

end Alias29.PairLite.Seed
