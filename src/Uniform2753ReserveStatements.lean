import Uniform2754ChainServiceNewTariff
import Uniform2753ScreenBridge
set_option autoImplicit false
/-! Statements only (no proofs yet) for the three quantities of `Uniform2753R1Reprice.py` that the
screen changes. The tariff `Uniform2753.Service.Tariff` is stated for the unscreened `newSR`/`newQ`
and a bare `reserve := 96`; here the same certificate is stated with the search ratios `sr` and the
reject rates `rt` as parameters, so the screened `screenSR`/`screenQ` can be plugged in. -/
namespace Uniform2753.Service.ReserveStatements
open Alt131 (ZR Z1 Z3)
open Uniform2754.Signing (acceptance wt build)
open Uniform2753.Bridge (offers)
open Uniform2753.Service.Tariff (tree fee hard sibC)
noncomputable section

abbrev Witness := ℕ × ℕ × ℕ × ℕ × ℕ

/-- Tariff witness value `z i`, as `Tariff.z` with the witness list as a parameter. -/
def zAt (ws : List Witness) (i : ℕ) : ℚ :=
  let x := ws.getD i (0,0,0,1,0); (x.2.2.2.2 : ℚ) / 10^12 * 2^x.2.1
def sibAt (ws : List Witness) : ℕ → ℚ | 3 => 1 | l => zAt ws (12+l)
/-- `Tariff.f` with the failure rate `rt l` as a parameter. -/
def fAt (ws : List Witness) (rt : ℕ → ℚ) (l : ℕ) : ℚ := sibAt ws l * zAt ws (8+l) * rt l
def avgAt (ws : List Witness) : ℚ :=
  wt 0 * zAt ws 1 + wt 1 * zAt ws 2 + wt 2 * zAt ws 3
def freshAt (ws : List Witness) (sr rt : ℕ → ℚ) (u : ℚ) : ℚ :=
  sr 0*(sr 1*zAt ws 4*(sr 2*zAt ws 5*(sr 3*zAt ws 6*zAt ws 7+fAt ws rt 3*u)+fAt ws rt 2*u)
    +fAt ws rt 1*u)+fAt ws rt 0*u
def reusedAt (ws : List Witness) (sr rt : ℕ → ℚ) (u : ℚ) : ℚ :=
  zAt ws 8*(zAt ws 9*(sr 2*zAt ws 5*(sr 3*zAt ws 6*zAt ws 7+fAt ws rt 3*u)+fAt ws rt 2*u
    +sibAt ws 1*u)+sibAt ws 0*u)
/-- One level of the signing moment recurrence (`Tariff.step`). -/
def stepAt (ws : List Witness) (sr rt : ℕ → ℚ) (j : ℕ) (v u : ℚ) : ℚ :=
  ZR*((1-acceptance)*v+acceptance*((j*(6/Z3) : ℚ)*v+avgAt ws*freshAt ws sr rt u+
    (j*(6/Z3)*(6/Z1)/512 : ℚ)*(zAt ws 15*reusedAt ws sr rt u)))
def UqAt (U : List ℕ) (j : ℕ) : ℚ := (U.getD j 0 : ℚ) / 10^6

/-- The sixteen price rows of `Tariff.rows` for a signing reserve `r` and a top-tree fee `top`
(`env['rows']`, Reprice.py:28-33; `r` is the bisected `mid`, `top` is `sign` of Reprice.py:23). -/
def rowsAt (r top : ℕ) : List ℕ :=
  [tree 3 + top, build 16 + r + 1 + fee 4, build 32 + r + 1 + fee 5, build 64 + r + 1 + fee 6,
   tree 0 + fee 0, tree 1 + fee 1, tree 2 + fee 2, 154,
   hard 3 + offers 0 + 1, tree 0 + hard 0 + offers 1 + 1,
   tree 1 + hard 1 + offers 2 + 1, tree 2 + hard 2 + offers 3 + 1,
   sibC 0, sibC 1, sibC 2, build 64 + r + 1 + hard 3]

/-- A tariff certificate for the row list `rs`: power witnesses (`Tariff.ws_ok`), the exact level
recurrence (`Tariff.exact_level`) and the strict tariff `< 2^16` (`Tariff.moment_lt`; Reprice.py:37,41,
`env['price'](mid)[0] < 65536`). -/
structure Cert (sr rt : ℕ → ℚ) (rs : List ℕ) : Type where
  ws : List Witness
  U : List ℕ
  ws_n : ws.map (·.1) = rs ∧ ws.length = 16
  ws_ok : ws.all (fun x =>
    let d := x.2.2.2.1
    decide (0 < d ∧ 16*x.1*d ≤ (d*x.2.1 + x.2.2.1)*3744996 ∧
            2^x.2.2.1 * (10^12)^d ≤ x.2.2.2.2^d)) = true
  exact_level : ∀ j < 26, stepAt ws sr rt j (UqAt U j) (UqAt U (j+1)) ≤ UqAt U j
  moment_lt : zAt ws 0 * ZR * UqAt U 0 < 2^16

/-- (1) Signing reserve (Reprice.py:34-41): the reserve `r` is admissible for the search ratios `sr`
and rates `rt` when the tariff certificate exists for `rowsAt r top`. The script takes the largest
such `r` (bisection over `-20000..20000`); only admissibility is stated, which is what a
`Tariff.reserve` constant has to satisfy. -/
def ReserveAdmissible (sr rt : ℕ → ℚ) (top r : ℕ) : Prop := Nonempty (Cert sr rt (rowsAt r top))

/-- The unscreened and the screened search ratios and reject rates. -/
def srOld (l : ℕ) : ℚ := (Uniform2753.Bridge.newSR l : ℚ) / 10^10
def rtOld (l : ℕ) : ℚ := Uniform2753.Bridge.rate l
def srScreen (l : ℕ) : ℚ := (Uniform2753.Bridge.screenSR l : ℚ) / 10^10
def rtScreen (l : ℕ) : ℚ := Uniform2753.Bridge.screenRate l

/-- The installed constant: reserve `96`, top-tree fee `14488`, unscreened ratios. -/
def installedAdmissible : Prop := ReserveAdmissible srOld rtOld (fee 3) Uniform2753.Service.Tariff.reserve
/-- The statement to establish for the screened quotas. -/
def screenedAdmissible (r : ℕ) : Prop := ReserveAdmissible srScreen rtScreen (fee 3) r

/-- (2) Keygen reserve (Reprice.py:42, `380 - key - ts[3].dc*412`): `key` is the value returned by
`top.test((524288,256,128,56,32,16,16,1),1)` and `dc` the offer shift of layer 3 (`0` or `-1`).
In `uniform2753_top.py:test`, for each of the two `z` (signing `z`, ref 12478; keygen
`z = 18447261662779191468`, ref 12511) the top fee is the least `fee` with `((z-24)/S)^fee * S >= cost + 1`
(`cost` the top tree's cost), and the returned `sign`/`key` is `fee - ref - tree 3`.
Only the formula is stated; no Lean counterpart of `key` identified. -/
def keygenReserve (key dc : ℤ) : ℤ := 380 - key - dc * 412

/-- (3) Census guard (Reprice.py:13-14, `Uniform2753R1Guard.census`): for `screen = True` the
accepted count is the sum of the first three entries of the census list `counts` of the layer, and
`q` is the reject rate rounded up, `ceil(10^7*(nx-ns)/nx)`. `counts` is the list returned by
`census(size, width, cuts, target, expected)`; its definition is not restated here. -/
def CensusGuard (counts : ℕ → ℕ) (nx ns q : ℕ) : Prop :=
  ns = counts 0 + counts 1 + counts 2 ∧ ns ≤ nx ∧
    (nx - ns) * 10^7 ≤ q * nx ∧ q * nx < (nx - ns) * 10^7 + nx

/-- The screened values `screenNS`/`screenQ` come from a census guard for each layer. -/
def ScreenFromCensus (counts : ℕ → ℕ → ℕ) : Prop :=
  ∀ i < 4, CensusGuard (counts i) (Uniform2753.Bridge.newNX i) (Uniform2753.Bridge.screenNS i)
    (Uniform2753.Bridge.screenQ i)

end
end Uniform2753.Service.ReserveStatements
