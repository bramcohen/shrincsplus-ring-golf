import Uniform2754HighSourceOrderedEventOrdKapNumerics
/-!
Shape facts of the exact kap tables (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.  Stacked on OrdKapNumerics
(branch bramcohen/amine-s1-OrdKapNumerics).  `set_option Elab.async false` because of the `decide +kernel` checks.

For the integer tables `kapTab6`, `kapTab8` (scale `kapD = 10000`, dates `s = 10 .. 41` in order):
* `kapDown` : every entry is at least the next one (kap is non-increasing in the date, so the list is read from `s = 10` down to `s = 41`),
* `kapGeD`  : every entry is at least `kapD` (kap >= 1).
-/
set_option Elab.async false
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

def kapDown : List Int -> Bool
  | q :: qp :: rest => decide (qp <= q) && kapDown (qp :: rest)
  | _ => true

def kapGeD (l : List Int) : Bool := l.all fun q => decide (kapD <= q)

theorem kapTab6_down : kapDown kapTab6 = true := by decide +kernel
theorem kapTab8_down : kapDown kapTab8 = true := by decide +kernel
theorem kapTab6_geD : kapGeD kapTab6 = true := by decide +kernel
theorem kapTab8_geD : kapGeD kapTab8 = true := by decide +kernel
/-- the Lam = 8 table dominates the Lam = 6 table entrywise -/
theorem kapTab_6_le_8 : (List.zipWith (fun a b : Int => decide (a <= b)) kapTab6 kapTab8).all id = true := by decide +kernel

#print axioms kapTab6_down
#print axioms kapTab8_down
#print axioms kapTab6_geD
#print axioms kapTab8_geD
#print axioms kapTab_6_le_8
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
