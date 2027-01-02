# Generic Warm lane recurrence without the worked load 22

Three general proofs currently import GenericCold for its transitive
environment. GenericCold contains an auxiliary cold-only invoice
calculation tied to freq22. None of its cold-only declarations is used
in those three importers. Their data and proof requirements can be
supplied by the general lane and tariff modules.

## Uniform high-lane identity

For any c ≥ 6, the existing bare coefficient function selects only
the zero outcome. Therefore sleepy (bare c) n k j is zero when j is
positive, and is denominator 0 times 2048^n at j=0. The proof is the
existing whenHigh induction. At zero fuel, unfold sleepy and bare.
At successor fuel the second recursive call has index j+1, which is
positive, and vanishes. Splitting on j=0 in the first recursive call
yields the extra factor 2048. The statement never uses load 22 or an
exact capacity of the worked example.

Move whenHigh unchanged from Roll22 to the general lane module.
Move laneCore, laneLimit, digitCore, mixCore, rowCore and collapseCore
with it. They use the same guarded exponents and the same narrowGroup
zero outside the supported degree. The old LaneCore can re-export both
the general lane module and the worked Pay22 supplier. Roll22 imports
the general identities and keeps all of its own existing computations.

The later LaneLift and HotCore need this generic lane module only.
HotSpan proves that unsupported hot and cold leaves vanish and bounds
a lookup on the remaining support. Its providers are MonotoneCore,
Share, and the already checked lane bounds. Bulk uses the generic
tariff table, transfer, and radius stack bound. Import Sparse, Share,
Prune and RadiusProofStack directly. No statement of GenericCold is
deleted, and the old specialized invoice evidence can still be built.

The graph experiment is incremental to the Monotone and forward price
splits. The result may still return individual load-22 dependencies
through other live paths. It does not retire the full terminal proof
or change a fee or a public certificate statement.
