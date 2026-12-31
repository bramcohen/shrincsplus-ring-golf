# Tactic exposure after narrowing the full import

On all nine W20 Frontier plans **every** launch already reaches Mathlib.Tactic via Alt131. Therefore keeping Tactic in both revised W22.I12 replacement headers has zero incremental external library cost while those paths stay fixed. Removing it from those two headers alone cannot save anything. Retain it for the first pilot.

For a later redesign, first suppose all full imports and their replacements cease to supply Mathlib.Tactic. Among other recorded external imports none leads to Tactic indirectly. At each bundle union the six direct Tactic holders in the bundle with the sets inherited from parent bundles, exactly as in NonceMathFrontier2752. Count a nonempty set if it is contained in the edited set. Maximizing over all 64 subsets gives these optimistic launch counts before any repairs.

| Plan | One | Two | Three | Four | Five | Six |
|---|---:|---:|---:|---:|---:|---:|
|189|5|5|9|22|123|189|
|190|5|5|10|22|124|190|
|207|6|6|12|28|157|207|
|240|7|8|15|34|142|240|
|242|9|9|18|41|177|242|
|283|12|13|24|54|177|283|
|371|12|13|25|57|286|371|
|499|12|13|24|56|436|499|
|529|12|13|25|58|453|529|

For 189 the sets are nested. Five have just Alt131. Four add Alias29Digest and Alias29Radix. Thirteen also add Uniform2754HighSourceTable. Another 101 add Uniform2754DrawPDigest. The final 66 also have ExtractWindow. Thus an isolated Alt131 edit can help at most five even under the optimistic assumption.

For the revised W22.I12 pair only, the other full imports remain, restricting attention to 164 launches. Price an idealized further deletion of Tactic at both replacement sites and all six existing sites, keeping Nat.Bitwise and the eight client patches. Subtract the external closure without Tactic from that with Tactic, keeping the remaining seeds fixed. Across 154 launches the difference is 661 modules and 213017056 main olean bytes apiece. Six have 662 and 213026648, four have 862 and 253259856. Total 35095825936 main and 57970620080 private file bytes across launches. Extra replacement needs can only reduce these differences. Unknown dependencies and actual emitted headers require a fresh check. These lengths cannot be translated proportionally into time or resident memory.

Run scripts/NonceMathTactic2752.py with the I3 external graph, I3 direct name file, I1 module report and W20 Frontier directory. No Lean or build.

W22.I13 | Keep Tactic at the first pilot, defer coordinated deletion | stage 2 | astra-w22 | high | this note | 0 μG | 0 incremental B | 0 incremental CPU s.
