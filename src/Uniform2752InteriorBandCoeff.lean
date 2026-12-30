import Uniform2752InteriorBandPriceFour

/-! A rectangular coefficient bundle for the four interior layouts.
See InteriorSlotCost2752.md. -/
namespace Uniform2752InteriorBandPrice
set_option autoImplicit false

abbrev Ten := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
abbrev Coeff := Ten × Ten × Ten × Ten × Ten × Ten × Ten × Ten × Ten × Ten × Ten × Ten × Ten × Ten × Ten

def row10 (l : List Nat) : Ten :=
  (l.getD 0 0,l.getD 1 0,l.getD 2 0,l.getD 3 0,l.getD 4 0,
    l.getD 5 0,l.getD 6 0,l.getD 7 0,l.getD 8 0,l.getD 9 0)

def rectangular (l : List Nat) : Coeff :=
  (row10 l,row10 (l.drop 10),row10 (l.drop 20),row10 (l.drop 30),row10 (l.drop 40),
   row10 (l.drop 50),row10 (l.drop 60),row10 (l.drop 70),row10 (l.drop 80),row10 (l.drop 90),
   row10 (l.drop 100),row10 (l.drop 110),row10 (l.drop 120),row10 (l.drop 130),row10 (l.drop 140))

def coefficients (T : Tariff) : Coeff :=
  rectangular (T.fees.map Prod.snd ++ T.columns.flatMap fun c =>
    c.count :: c.shift :: c.pairs.map Prod.snd)

end Uniform2752InteriorBandPrice
