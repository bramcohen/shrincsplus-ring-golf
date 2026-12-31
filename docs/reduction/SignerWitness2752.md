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
