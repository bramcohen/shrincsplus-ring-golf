import Uniform2754OutsideTripleEdgeFast
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
set_option maxHeartbeats 22000000
set_option maxRecDepth 24000

def addUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => addUp f n + f n

def quick (h cap : ℕ) (final : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,r => final r
  | n+1,l,r => if r < 2^h then
    addUp (fun i =>
      let d := 2^(h-i-1)
      let c := ((r+d)/(2*d)) * (2*d)
      match Nat.ble l (c-d) with
      | true => now (min (2^h) (c+d)) (quick h cap final n (r+1))
      | false => 0) cap
    else 0

def combined (h r : ℕ) := if r = 2^h then 1+2^64 else 1

theorem long11 : quick 11 11 (combined 11) 12 0 0 = 176436 * 2^64 + 12301240 := by decide +kernel
#print axioms long11
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
