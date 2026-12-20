import Alias29FastRows

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

open _root_.Alias29.FastRows

def piece (d k z : Nat) :=
  let n := 2^k
  let l := 2^d+1
  let u := if 2049 ≤ l then n else (min n (z+l)-z) + min n (z+l-2049)
  let e := if 2049 ≤ l then 0 else (if z < n then 1 else 0) +
    (if (z+l-1)%2049 < n then 1 else 0)
  (u-e+e*65536) * 2^(10-k) * 65536^d

def word (d k t s : Nat) :=
  acc (fun i => piece (d+i) (k+i) ((s*2^i+1024)%2049)) t

def cost (w c : Nat) :=
  acc (fun i => ((w >>> (16*i)) % 65536) * (c^i * (2^96)^(18-i))) 19

def valid (w c u : Nat) : Bool :=
  2^48 ≤ u || cost w c * 2^48 ≤ u * (1024*(2^96)^18)

#print axioms valid
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
