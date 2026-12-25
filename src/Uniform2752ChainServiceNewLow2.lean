import Uniform2752ChainServiceNewLowChain
import Uniform2752SaltQuote
import Uniform2752BridgeStrict
set_option autoImplicit false

/-! 2,752 port of `Uniform2754ChainServiceNewLow2` (tier 2, tree weight 2), parametric.

The 2,753 file is a 2-weight chain of generated tables ending in a `Bill` and
`price : Paid v 2 ((bill.R:ℝ)/S)`.  This module states the same theorem for ANY certified table `A` of ANY shape `s`
(`Certified` of `Uniform2752ChainServiceNewLowChain`) and ANY bill that passes `checkBill`; the 2,752 data
(`raw`, `ls`, `rows`, `bill`) is not written here: it comes from the generator
(`specs/reuse2752-chainnew-numeric.md`, section Low2) and is supplied as a `Certified` term plus a `Bill`.
Numerals kept: rate `3744996` and its two integer bounds `18446798701602677371 <= v*S <= 18446798701602677395`
(`zS_rate`, equal for the 2,752 profile since `BUDGET_SIGN = 3744996` on main).  The acceptance chance is
`Uniform2752.Bridge.chance d 3` for the 2,752 layer data `d` (e.g. `Uniform2752.Bridge.strict`); the offer
count of this tier is `d.O 3` (1328199 in the 2,753 and strict rows) and enters as the join size `n` of the root.
NOT compiled (no toolchain). -/
namespace Uniform2752.Service.Fee.Ordinary.Low2
open Alias29.SearchCost Alias29.Signing Uniform2752.Trees

noncomputable abbrev v : ℝ := Alias29.Signing.rate 3744996

theorem price {n : ℕ} {s : Shape} {A : List ℕ}
    (cert : _root_.Uniform2752.Service.Fee.Ordinary.Certified v 18446798701602677395 2 s A)
    (J : _root_.Uniform2752.Service.Fee.Ordinary.Bill)
    (ok : checkBill 18446798701602677371 18446798701602677395 J A A = true)
    (d : _root_.Uniform2752.Bridge.Data)
    (hit : (_root_.Uniform2752.Bridge.chance d 3 : ℝ) = (J.B : ℝ) / Tt) :
    _root_.Uniform2752.Salt.Last v 2 (_root_.Uniform2752.Bridge.chance d 3 : ℝ)
      ((J.R : ℝ) / S) (.join (J.b + 1) J.C n s s) :=
  _root_.Uniform2752.Service.Fee.Ordinary.price_of_cert (zR_one _) zS_rate.1 zS_rate.2 cert J ok hit

#print axioms price
end Uniform2752.Service.Fee.Ordinary.Low2
