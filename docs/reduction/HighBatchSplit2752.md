# Separate the six High Batch checks

The VM inventory records a 16.2811 GiB process peak for
Uniform2754PairedHighBatch in P-ktctrue-vm. Its source matches
the integration base. Confirm the dependency trace and build
mode when transferring the peak.

Move the existing definitions and three arithmetic lemmas to a
core module. Move each of at3f0 through at3f2 and at6f0 through at6f2
to its own file importing the core. Each statement and proof uses
only the common core and its imports. No check uses another check.
Retain the original namespace and options in each file. The
original module imports all six files, so existing consumers still
receive the same six declarations and the core. The theorem texts
and arithmetic stay intact.

Measure the core as well as the six checks. A high core peak would
implicate a definition or shared proof. A high peak in a solo check
would require a smaller proof inside that check. The six separate
files price memory held between checks. Their compiler result gives
no per-declaration comparator memory measurement.
