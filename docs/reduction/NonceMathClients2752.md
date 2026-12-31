# Revised pilot after downstream import audit

This supersedes the two-file edit recipe in W22.I12. Its bundle counts are unchanged. The smaller timing sample in W22.I3 missed eight consumers on main. Use ordinary headers throughout.

On main 7804c3cce72a880fb2c3c1c63c311fa1ca3e8264 take all flat clients reaching Expand or Alias29PortProb unless they still reach Uniform2752SpillTail, the third local full import on this revision. There are 6182 such names, with 6181 exact source matches and 180935734 bytes of archived ilean. Assembly2752Limits lacks a match. For each matched client, collect Mathlib owners of explicit constant references. Subtract the external closure of Mathlib.Tactic, Mathlib.Data.Nat.Bitwise and all other known retained external imports of the client and its ancestors. The following additions cover every residual owner in the matched sample. Unknown external routes may already cover some. Explicit references do not check syntax, inferred terms, instances or tactics.

| Consumer | Add ordinary import |
|---|---|
| Alias29Gate, Alias29Scan, Alias29SearchMoment, Uniform2754CallsCell | Mathlib.Data.BitVec |
| Alias29PortGeo | Mathlib.Analysis.Convex.SpecificFunctions.Basic |
| Uniform2752FinalPProductPairsV2 | Mathlib.Data.NNRat.BigOperators |
| Uniform2754OrdinaryHistoryProbeMiddle | Mathlib.Data.Nat.Choose.Multinomial |
| Uniform2754OutsideTripleResidualScreen | Mathlib.Algebra.Order.Chebyshev |

Keep the W22.I12 pair replacement at Expand and Alias29PortProb. These eight extra ordinary import lines cost 284 bytes. Even importing all five new paths at once adds just 11 external modules over the replacement pair alone, 1373936 main olean bytes and 4485824 private bytes. On the separate frozen I3 graph the conservative difference from full Mathlib with all these additions and all other known seeds present is 5324 modules, 1023946608 main bytes plus 2203670288 private bytes. This is file length only. Unknown generated headers and different sources on that graph remain risks. Queue-check the clients and final roots before taking credit.

Run scripts/NonceMathClients2752.py with builds, the I3 external graph and I3 direct name file. The script prefers the large lowbal1 archive and fills gaps from jobs before 20261231T044000. No Lean execution.

W22.I12 revised | Two roots and eight client headers on Frontier.189 | stage 2 | astra-w22 | high | this note | 0 μG | +362 B replacing +78 | −86.92 CPU s sensitivity, 0 credited. Do not add to W22.I3.
