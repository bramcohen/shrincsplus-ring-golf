-- Based on Alias29PortNumbers and Alias29PortNum.
import Alias29PortNumbers
namespace ShrincsGolfCandidate.Match.Num
local notation "ℕ" => Nat
def raiseBy (x : ℕ) : ℕ → ℕ
  | 0 => S
  | n+1 => raiseBy x n * x / S + 1
def upper (m x : ℕ) := raiseBy x m

def byModulus (b n T mn zn f e : ℕ) : Bool :=
  let L := exL (b * mn) n 0 S
  Nat.ble (upper b (phiU mn zn f f 0 S (S * mn / D + 1)) * S * D ^ T * 2 ^ (e + 10))
    (1023 * zn ^ T * (L * L)) && Nat.ble 1 L && Nat.ble 1 zn && Nat.ble zn D &&
    Nat.ble (2 * mn) ((f + 1) * D)

end ShrincsGolfCandidate.Match.Num
