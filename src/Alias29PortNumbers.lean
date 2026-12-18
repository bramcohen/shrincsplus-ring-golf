import Std
namespace ShrincsGolfCandidate.Match.Num
local notation "ℕ" => Nat
def S : ℕ := 2 ^ 160
/-- Denominator of the parameters `μ` and `z`. -/
def D : ℕ := 4096

/-- Upper bound for an exponential series with argument `x / S`. -/
def expU (x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, t => 2 * t
  | f + 1, j, t => t + expU x f (j + 1) (t * x / (S * (j + 1)) + 1)

/-- Upper bound for `phi`. -/
def phiU (mn zn g : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, a, y => 2 * (a * expU y g 0 S / S + 1)
  | f + 1, k, a, y => (a * expU y g 0 S / S + 1) +
      phiU mn zn g f (k + 1) (a * mn / (D * (k + 1)) + 1) (y * zn / D + 1)

/-- `b` squarings, rounded up. -/
def powU : ℕ → ℕ → ℕ
  | 0, x => x
  | b + 1, x => powU b (x * x / S + 1)

/-- Lower bound for `ex`. -/
def exL (ln : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, t => t
  | f + 1, j, t => t + exL ln f (j + 1) (t * ln / (D * (j + 1)))

/-- `pT` at `2 ^ b` residues, lists of `n`, `T + 1` pairs is at most `1023 / 2 ^ (e + 10)`. -/
def check (b n T mn zn f e : ℕ) : Bool :=
  let L := exL (2 ^ b * mn) n 0 S
  Nat.ble (powU b (phiU mn zn f f 0 S (S * mn / D + 1)) * S * D ^ T * 2 ^ (e + 10))
    (1023 * zn ^ T * (L * L)) && Nat.ble 1 L && Nat.ble 1 zn && Nat.ble zn D &&
    Nat.ble (2 * mn) ((f + 1) * D)

end ShrincsGolfCandidate.Match.Num
