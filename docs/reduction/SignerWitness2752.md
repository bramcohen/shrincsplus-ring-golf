# Signer and written execution witnesses

Use the argument of NoRvTactic2752 at
17dce669e408f8d641d354d09d71133e87de83f3 on bramcohen/astra-w22-norvtactic.
Base main is 7eb47ddebe0ef098ff0499388ae765d7e6012c25.
The private alias-goals.tsv input has SHA256
561d16af11a8c236069a500ff7fa3620b1036e4111dfaf5546048671c96880d6.
Select the 374 signer and eight written rows, in 82 modules.

For instance the first LowerFoldCode statement becomes

~~~lean
abbrev evenEarly.res : Result :=
  eval% ((symRun {} firstEven 0x1000 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem evenEarly : (symRun {} firstEven 0x1000 5) = some evenEarly.res :=
  Eq.refl (some evenEarly.res)
#print axioms evenEarly
~~~

The candidate is a transparent value of the five-field Result type.
Its equality proof is reflexivity at the right side. Acceptance
requires conversion of the original closed left side to that value
inside some. A default from none cannot satisfy this requirement
because none and some have different constructors. If the left side
reduces to some v then injectivity identifies v with the candidate.
Keep the exact execution expression, name and theorem proposition.
All generated equalities need independent kernel checks and reported
axioms. The materializer can change expression sharing and cost.

There are 378 calls on main. Keep main versions of SignHalfUpper2752
and SignOfferZeroCode since their surrounding code has changed but
their ordered commands agree. Two modules absent on main supply the
remaining four calls. Isolate those in a second commit using the
exact source blobs from the table. SignLogSeekRootRows2752 uses
da438312aa75c3c64c9c6891c7a0788d1e783c67 and SignLogStoreSite2752
uses 40b40c9c51409ef1b63dae27127503b6f0a6ae26. These need the
corresponding log integration modules. Coordinate retirement of the
command module with W22 after all clients are migrated.

## Verification and integration

W22 already supplied all 378 main calls at
17a7637b3f86ed378bbd97687202fb3b5bcf5a8f. The W20 implementation
is restricted to the other four calls. Use the two-file overlay
95fea9e9b3ed481b8132d8c2c982e4cd7d2005bd on
bramcohen/astra-w20-norvtactic-overlay based directly on the signer
pin 3ad7f2a43c69674b7e5419c7a5b88b8a6d04c57c. Both source blobs
match the scope list. The overlay is exactly the output of W22's
NoRvTactic2752.py on the two signer-pin files.

Run `python3 -I -B docs/reduction/scripts/SignerWitness2752.py FILE`
with the private scope TSV and the cited Git objects. The audit
verified 374 signer plus eight written propositions in 82 modules.
It checked each command at its recorded source line and the same
ordered commands on the integration pin. Replacing each generated
triple by its command recovers the full source modulo the two direct
import rewrites. All 382 names, terms, expected types, reflexivity
proofs and axiom commands match. No other command remains in those
82 files.

The 80-file W22 patch against its main base passed git apply --cached
--check against a temporary index at the signer pin. Apply the patch
instead of copying main files over the two divergent signer modules.
This preserves surrounding changes. The four-call overlay produced
zero leanscan flags. The 80-file main slice had one existing local
macro in SignPackSplit, line 79 before rewriting, 93 after. Reported
separately. These static checks do not show that eval% is in scope
at every use or that reduction fits the kernel resource limits.
Use queue results and the emitted axiom lines for those claims.
