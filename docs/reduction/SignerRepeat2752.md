# Repeated proofs in the SignLog selection

The largest projected hand-proof family in [ResidualMix](ResidualMix2752.md)
does not have many identical whole proofs. Across 1723 SignLog inputs
of all kinds, 7769343 raw B, a lexical scan finds 6287 distinct
normalized by-block strings. Keeping one copy of each and paying
nothing for references would remove 62328 B from these strings.
Charging 16 B per additional use and skipping losses gives 56485 B.
The 971152 repeated bytes of context lines are a different screen,
already overlapping the minifier and signer header proposals. Do
not claim the sum.

This screen removes apparent comments by regular expression, collects
top-level context lines, recognizes theorem and lemma starts through
the next unindented line and collapses whitespace after the first
literal `:= by`. It can miss proofs, cross boundaries or equate
different terms. An unqualified identifier can resolve differently
in two namespaces. No automatic substitution is justified.

## One checked source match

In OwnerMenu2752 the private result proof has a 3213-byte body
from its assignment through the last keep/trans application.
The identical bytes occur in SignLogA5TipResult2752.installed,
SignLogCapMenuComplete2752.resultPrefix and
SignLogCapWalkTip2752.priceResult. Publish one bridge inside the
original OwnerMenu context, leaving result private.

~~~lean
theorem resultFromTip (e : Entry s p f a n) (b : Back q s u v p f a n)
    (d : OwnerTip.Done v t p f a n) : Result q s u t p f a n :=
  result e b d
#print axioms resultFromTip
~~~

Each caller retains its own binders and target. Apply
`_root_.Alias29.U2752.Signer.OwnerMenu.resultFromTip e b d`.
Entry fixes the input state, pointer and indices. Back fixes the
hash, intermediate states and lookup relation. Done supplies the
last state. Together they instantiate every variable of result,
including the intermediate u in the conclusion. No extra path or
cost premise is introduced. Keep all three original theorem names.
The bridge must be in scope in all three module closures before
using it. The statement comparison and body equality are source
evidence, with elaboration and replay pending.

Reserve 256 B per new application and 512 B for the bridge,
imports and report. This leaves 8359 raw B before overlap.
Zero μG, no CPU saving claimed. Do not extrapolate this example
to the rest of SignLog. Any substantial reduction needs shared
statements or a narrower dependency closure.

Run [SignerRepeat2752.py](scripts/SignerRepeat2752.py) with
python3 -I -B on the FullScope directory. Use signer and new
from ResidualMix. Put the signer SignLog sources plus OwnerMenu2752
in signtext and the additional SignLog sources in src with their
original .lean suffix. The script checks source identities.
