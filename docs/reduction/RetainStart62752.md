# Componentwise first transition at load six

For width 16 the first merged panel has 77 row vectors. Its raw
transition has 267 positive destination states. The first two degrees
together have twelve, so check these as one exact batch before
increasing the slice. Use the packed rank normalization from
RetainCached2752. In each slice compare the list of states and weights
directly with a Python-generated literal. This certifies the entire
slice input needed by the next transition.

For any state price, filtering the source list by a partition into
consecutive bands partitions the sum of the rendered weights. The
radix merge in each band preserves this sum even if a destination
occurs in several bands. Thus concatenating separately checked lists
is valid for the common-denominator recurrence. There is no division
at a band boundary. Represent zero-weight outputs by omission, using
the same state index and tag reset as the unpartitioned evaluator.
