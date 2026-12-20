import Uniform2754HighSourceOrderedEventOrdKapNumerics
/-!
The per-run kid-site condition on the kap tables (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Imports OrdKapNumerics (integrated: `kapD`, `kapTab6`, `kapTab8`).  `set_option Elab.async false` for the `decide +kernel` checks.

The condition `u * kap^2 <= Lam * (Lam - 1) * (Lam - kap)` with `u = wbar * Lam`, `wbar = 1438 / 100000`, i.e. `wbar * kap^2 <= (Lam - 1) * (Lam - kap)`,
checked exactly on every entry `kap = Q / kapD` of the integer tables.  Multiplying by `100000 * kapD^2`:
  `1438 * Q^2 <= 100000 * (Lam - 1) * kapD * (Lam * kapD - Q)`.
* `kapCondOk Lam Q` : this inequality for one entry (`Lam` as an integer),
* `kapTab6_cond`, `kapTab8_cond` : it holds for all entries of `kapTab6` (`Lam = 6`) and `kapTab8` (`Lam = 8`).
-/
set_option Elab.async false
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

def kapCondOk (Lam Q : Int) : Bool :=
  decide (1438 * Q * Q <= 100000 * (Lam - 1) * kapD * (Lam * kapD - Q))

def kapCondAll (Lam : Int) (l : List Int) : Bool := l.all (kapCondOk Lam)

theorem kapTab6_cond : kapCondAll 6 kapTab6 = true := by decide +kernel
theorem kapTab8_cond : kapCondAll 8 kapTab8 = true := by decide +kernel

/-- the entry with the least slack is the first one (largest kap) -/
theorem kapTab6_cond_head : kapCondOk 6 53965 = true := by decide +kernel
theorem kapTab8_cond_head : kapCondOk 8 64669 = true := by decide +kernel

#print axioms kapTab6_cond
#print axioms kapTab8_cond
#print axioms kapTab6_cond_head
#print axioms kapTab8_cond_head
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
