# Reusing sorted input columns at load six

The degree-four certificate at width 16 exceeded 5950 MiB when it
included the full first-start calculation. Reuse a literal list of
all 182 sorted columns to separate that calculation from each
destination check. The source list equality fits in 2.64 GB in
scratch. There is no hash comparison. The check includes the
counts, both tags, mode bits, early index and full integer weight
for each entry. Rewriting by this equality under the right fold
preserves every bundled row and every downstream price.
