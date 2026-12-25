import Uniform2752FinalPAveraged
import Uniform2752FinalPBudget0
import Uniform2752FinalPInstanceShort
set_option autoImplicit false
/-! # Index of the parametric (scan point `P`) port

Entry point (2,752 sheet port: every 2,754 numeral is a field of `ScanSheet` or a hypothesis). Everything below is stated for a point `P : Point` (fields `h`, `hpos`, `T`, `fit`,
`K = 29*h`, `ratio P = K/4002`) with `InScan S P` for a scan sheet `S : ScanSheet` (the scan interval `S.Klo <= P.K <= S.Khi`). The
reference point is `Draw2754P.Instance.P0`; the point literals occur only in `Uniform2754DrawPInstance`.

## Modules, in dependency order
* Draw layer: `Uniform2754DrawP{Scale,Map,Layout,ExactDraw,Digest,Law,Kernel,Draw,Price,Batch,CallsDraw,Replay}`
  parametric twins of the digest/draw objects (`ratio`, `acceptance`, `pass`, `dist`, `layout`);
  `Uniform2754DrawPInstance` fixes `P0` and proves the equalities with the old objects.
* Event and game: `FinalPEvent` (`Wide.Scan2754P.Input/event/game`), `FinalPScan` (`next`, `scan`, `prob`, `tries`),
  `FinalPSmall`, `FinalPStrong` (`Spec P`), `FinalPPoint`, `FinalPDraw`, `FinalPCases`.
* Interval and caps: `FinalPInterval` (`ScanSheet`, `InScan`), `FinalPMeanCap`, `FinalPWeak` (endpoint checks are `ScanSheet` fields),
  `FinalPMarks`, `FinalPMean`.
* Set and scan twins: `FinalPSetEvent`, `FinalPSetOmit`, `FinalPSetFlags`, `FinalPPay`, `FinalPReg`,
  `FinalPFixedCost`, `FinalPReplay`, `FinalPLocal`.
* Averages: `FinalPAverage` (`finishMeanP`, `scaledMeanP`), `FinalPClean` (`RawAux`, `short_mean`).
* Window: `FinalPMeanOK` .. `FinalPMeanOK4` (the mean-OK lemma at `P`), `FinalPWindow` (structures),
  `FinalPTail` and `FinalPInsert` (tail step and insertion of the hinge), `FinalPWindow2A` (`WindowBudget2`,
  `PiM`), `FinalPWindow2` (`mean_ok`), `FinalPWindow3` (`Window.boundP`).
* Rows and schedule: `FinalPRow` (`early`), `FinalPFixedRow` (`rawAux_of_budget`, `fixedRow`, `singleRow`),
  `FinalPCap` / `FinalPPostedCap` (`shortRaw`, `shortGame`, `postedShortRaw`, `postedShortGame`),
  `FinalPPostedGame` (`postedMasked P`), `FinalPSchedule` (`strongSchedule`, `weakSchedule`).
* Target: `FinalPAveraged`: `Strong2752P.underAverage`.
* Reference-point bridge: `FinalPInstance` (`shortWeak_P0`, `weak_price_P0`, `short_price_P0`),
  `FinalPInstanceGame` (`toP`, `toP_game`: the old game is the game at `P0`), `FinalPInstanceShort`
  (the four old short statements, recovered), `FinalPHinge0` (`excess_P0`, `dom_of_K_le`, `dom_fails`),
  `FinalPBudget0` (`budget_P0`: the budget bundle is inhabited at `P0`).

## Inputs of `Strong2752P.underAverage`
* the point `P` and `S : ScanSheet`, `hK : Final2752P.InScan S P`;
* the budget `b : Final2752P.WindowBudget2 S P Lb Mb B`, whose fields are: `0 <= Lb, Mb, B`;
  `excess` (the hinge price, `actualGrid.sumFee` of the hinge `max 0 (ratio P * v - base)` is at most `Lb/10^6`);
  `mean` (`ratio P * sumFee linearFee <= Mb/10^6`); `heavy` (`ratio P * (pooledCost + 2/10^16) <= B/10^6`);
  `hd : B + PiM Mb <= S.heavyCap`; `total : Lb + headerReserveP S P * 10^6 + B + PiM Mb <= S.total`;
  `rawMean : Mb <= S.linCap * ratio P`; `rate_ge` (all rates of `AllRows.rows` are at least 1);
* the game-level premises, unchanged from the old statement: `low : 3 <= Q`, `hi : Q-2 <= 2^127`,
  `hn : n k i <= 2^41`, `law : Laws keys fail`, `c : Comparison P ..`, `loss`, `top`.
`RawAux` is derived from `b` (`rawAux_of_budget`); the mean condition is the theorem `mean_ok`.

## Inputs of `budget_P0`
The reference-point ledger facts `RepriceFacts S adj hr hv` (what `Draw2754.reprice` gave from the 2,754 `Prices` hypothesis).
Its `excess` field is proved by `excess_P0`, which needs `P.K <= 5013` (`dom_of_K_le`; fails from 5014,
`dom_fails`): beyond that point the hinge price is a genuine input.
-/
