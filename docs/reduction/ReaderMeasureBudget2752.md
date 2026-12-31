# Section 4 resource scenario

At e79812e90 count the files matching ReaderMeasure*.lean and
ReaderInstalled*.lean in src. Charge this inventory once at row
4 under G3.2. The former group has 60 files and 143021 bytes,
the latter 79 files and 359027 bytes. The combined 502048 bytes
leave 22240 bytes of the allocated 524288 before any pruning or
additional transcription. This counts the branch inventory,
including superseded routes. It omits as yet unwritten arguments
and families assigned to other sections. The 10 GiB column is
the planned per-process ceiling. No peak is established here.

Use the same sensitivity calculation as ReaderPhysicalBudget2752
at 066dd48af on bramcohen/astra-w19-supplier. Under separate
processes at 694.29/21 seconds each, 139 processes cost 4595.54
seconds against 460 allocated. This is a comparison scenario,
not a measurement. Contention, different declarations, export
and replay could all change this substantially.

The measure and lookup identities, couplings and transports
are exact. The local inequalities for live hits spend the
existing R10 fees inside the source bill. Do not add the bill
again. Thus zero means zero incremental μG, including on rows
that merely justify a charge accounted by another family. For
example the 24 exclusions enter readerGamma and the inflation
already appears in readerGamma' on the paying side. Dropping
the exclusion proof would also lose positivity of the conditional
denominator, so this is not a stand-alone relaxation.

One zero-cost optimization candidate is to group fifteen short
ReaderMeasure files (each below 2000 bytes) into five groups of
three where the dependency order permits, preserving namespace
boundaries. Budget 30 bytes per eliminated internal header,
or 300 bytes. At half the process cost attributed to startup,
ten avoided starts save 165.31 seconds. This is conditional on
the grouping passing the dependency, scope, heartbeat and peak
checks. With no startup overhead the seconds saving vanishes.
No change to a probability bound is required.
