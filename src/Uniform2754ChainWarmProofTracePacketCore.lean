import Uniform2754ChainWarmProofTraceWildMath
import Uniform2754ChainWarmProofTraceWideBits
namespace WarmCore.Packet
open Token
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

def units (l : Nat) := accumulate (fun j => large^j) (l+1)

def entries (v l z : Nat) (r : Nat) : Nat :=
  accumulate (fun j => if z == 1 && j == l then 0 else amount v (2*j+z)*r^j) (l+1)

def join (v l : Nat) :=
  entries v l 0 large + entries v l 1 large * large^(l+1)
def bound (v l : Nat) := entries v l 0 1 + entries v l 1 1

def table (l : Nat) (D : Sheet) (idx : Nat) := D (idx/10) (idx%10)

def inner (a : Row) (x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let v := (x >>> (256*k)) % (2^256)
    inner a x k + (v >>> 7) * a (v%128)

def fee (l data : Nat) :=
  let ones := units (l+l+1)
  Bits.scale (data + (2^500-1)*ones) ((2^524-1)*ones) 500

def pass (l : Nat) (D : Sheet) (len x value : Nat) :=
  let m := fun i => table l D i
  decide (inner (fun i => bound (m i) l) x len + 2^500 ≤ large) &&
  fee l (inner (fun i => join (m i) l) x len) == value
