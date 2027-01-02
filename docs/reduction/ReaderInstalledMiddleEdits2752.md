# Local middle edits (R.13.6.2.u6 and u9)

The finite argument is in `ReaderMiddleEditCount2752`. The installed reader application
is separate work on the integration branch.

## Approach

Charge a winning row to the rows that can be reached by editing its
selected word. Retain only a fresh offer with the same target on the
destination. No distribution on the whole vector of retained labels
is required. Exclusions may depend on the source row.

## Estimate

The constants below are measured by inspecting Uniform2754Menu,
Uniform2752ReaderWordLaw and ReaderPath2752. A word has N = 2^256
possible values. Each label has at most N m preimages where
m = ceil(2^64 / 131) / 2^185. Excluding at most 24 labels leaves at
least N (1 − 24 m) admissible replacements per winner. Hence the exact
charge is m / (1 − 24 m), the existing readerGamma.

## Worked argument

Fix a step. The run fixes the query and history. The middle decoder
and hidden request fix the requested coordinate and target. Choose the
target of any such offer, defaulting to zero on rows without one.
A hit gives a fresh offer and the requested target equals the value
of the selected coordinate.

Pair each winner with every replacement word outside its excluded
labels. Map the pair to the edited usable row and the original word.
The edited row still has a fresh middle offer with the same target,
so it is charged by the installed opportunity rule. The original word
passes the ordinary test for that destination target. Recovering the
winner from the destination and old word and reading the replacement
from the destination prove injectivity. This needs no inverse law
on nonwinning sources.

Sum over the dependent pairs on both sides. The source cardinality is
at least the number of wins times N (1 − 24 m), by the menu norm bound.
The destination cardinality is at most the number of charged rows
times N m, by the ordinary word bound. Cancel positive N and divide
by positive 1 − 24 m. Summing over steps gives the middle transfer.

Concrete word observations and edits satisfying the recovery, exclusion
and retention conditions are gaps. No independence or injectivity of
the reader's full trace is assumed.

## Independent count

The finite argument in ReaderMiddleEditCount2752 uses an accepted set
per destination with cardinality bounded by N m. Taking this set to be
the ordinary word test above recovers the same estimate. The bound is
stated using Probe.ceiling, definitionally equal to readerGamma. This
keeps the finite count independent of the installed machine.
