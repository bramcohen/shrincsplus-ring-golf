import Alias29PortNumbers

/-! Copied unchanged in content from the private tree (`Uniform2753CapCheck`, based on
`Alias29PortNumbers` and `Alias29PortNum`); layout-free.  The definitions live in the namespace
`ShrincsGolfCandidate.Match.Num.Cap2752`, so they cannot collide with a later port of the 2,753
originals.  `byModulus b n T mn zn f e` is the decidable check that `modulus_sound` turns into
`pT (Fin b) n n (T+1) ≤ 1023/2^(e+10)`. -/
namespace ShrincsGolfCandidate.Match.Num
namespace Cap2752
set_option autoImplicit false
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

end Cap2752
end ShrincsGolfCandidate.Match.Num
