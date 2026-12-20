/-!
Exact integer checks of the K = 0 kap table (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Imports only two Mathlib modules (no `Mathlib` umbrella); independent of the Site chain.  `set_option Elab.async false` because of the
`decide +kernel` checks.

The table `kap_s` of the numerics is the larger root of `x^2 - (1 + k') x + k' (1 - SL * wbar * Lam) = 0`, `k' = kap_(s+1)`, `kap_41 = 1`,
`wbar = 0.01438`, slack `SL = 1.10`.  Here is an exact upper table `Q_s / 10000` (rounded UP, integers `Q_s`, dates `s = 10 .. 41`, listed from `s = 10`):
each step is a SUPERSOLUTION of the quadratic recursion, i.e. for consecutive entries `q = Q_s`, `q' = Q_(s+1)` (scale `D = 10000`)

  `2 q >= D + q'`   and   `10^6 q^2 - 10^6 (D + q') q + q' D c >= 0`,   `c = 10^6 (1 - SL * wbar * Lam)`

(`c = 905092` for `Lam = 6`, `c = 873456` for `Lam = 8`); so `q >= ` the larger root, and `Q_10 <= Lam * D`.
All comparisons are exact integer arithmetic checked by `decide +kernel` (no `native_decide`).
-/
set_option Elab.async false
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-- scale of the table -/
def kapD : Int := 10000

/-- one step of the supersolution check, with `c = 10^6 (1 - SL * wbar * Lam)` -/
def kapOk (c : Int) (q qp : Int) : Bool :=
  decide (2 * q >= kapD + qp) && decide (1000000 * q * q - 1000000 * (kapD + qp) * q + qp * kapD * c >= 0)

def kapCheck (c : Int) : List Int -> Bool
  | q :: qp :: rest => kapOk c q qp && kapCheck c (qp :: rest)
  | _ => true

theorem kapCheck_cons (c : Int) (q qp : Int) (rest : List Int) :
    kapCheck c (q :: qp :: rest) = true <-> kapOk c q qp = true /\ kapCheck c (qp :: rest) = true := by
  simp [kapCheck]

/-- Lam = 6, slack 1.10 -/
def kapTab6 : List Int := [53965, 52824, 51678, 50527, 49370, 48207, 47038, 45862, 44679, 43488, 42289, 41081, 39863, 38635, 37395, 36142, 34875, 33593, 32293, 30974, 29633, 28266, 26869, 25437, 23963, 22437, 20846, 19168, 17369, 15387, 13081, 10000]

/-- Lam = 8, slack 1.10 -/
def kapTab8 : List Int := [64669, 63205, 61736, 60262, 58782, 57295, 55801, 54300, 52791, 51274, 49748, 48213, 46667, 45110, 43540, 41956, 40357, 38742, 37108, 35453, 33773, 32066, 30326, 28548, 26724, 24844, 22892, 20845, 18666, 16287, 13558, 10000]

theorem kapTab6_ok : kapCheck 905092 kapTab6 = true := by decide +kernel
theorem kapTab8_ok : kapCheck 873456 kapTab8 = true := by decide +kernel
theorem kapTab6_len : kapTab6.length = 32 := by decide +kernel
theorem kapTab8_len : kapTab8.length = 32 := by decide +kernel
theorem kapTab6_head : kapTab6.head? = some 53965 := by decide +kernel
theorem kapTab8_head : kapTab8.head? = some 64669 := by decide +kernel
theorem kapTab6_head_le : 53965 <= 6 * kapD := by decide +kernel
theorem kapTab8_head_le : 64669 <= 8 * kapD := by decide +kernel
theorem kapTab6_last : kapTab6.getLast? = some kapD := by decide +kernel
theorem kapTab8_last : kapTab8.getLast? = some kapD := by decide +kernel

#print axioms kapCheck_cons
#print axioms kapTab6_ok
#print axioms kapTab8_ok
#print axioms kapTab6_len
#print axioms kapTab8_len
#print axioms kapTab6_head
#print axioms kapTab8_head
#print axioms kapTab6_head_le
#print axioms kapTab8_head_le
#print axioms kapTab6_last
#print axioms kapTab8_last
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
