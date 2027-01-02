# Last rank from equal alphabet words

An alternative to HeavyRankColumn avoids storing the lookup tables.
Group the sequence of target words in order. Maintain a list of
pairs (word, multiplicity), incrementing the first multiplicity
when the incoming word agrees and prepending a singleton otherwise.
For every function f into the naturals, the sum of multiplicity times
f of the word increases by exactly f of the incoming word in both
cases. Induction gives equality with the original mapped sum, with
no sortedness or positivity precondition. In the final alphabet
the 2025 words occupy 315 contiguous runs.

Take f(w) to be the product over requested masks m of
LoadFamily.fastBelow 8 w m. The existing fastBelowEq and
indexedBelowEq give the corresponding indexed product. Summing them
is exactly maskCost. Remove zeros and sort masks by trimCost as
before. This also works on masks outside 0 through 15. The oracle
equation and all downstream arguments are unchanged.

The optional offline generator tools/heavy_rank_columns.py still
reproduces the original audit inputs. Their SHA-256 digests are

* HeavyRankData2752.lean 427612794258c2b47e916cb133d97145d7c15f4a25301e2d0f5bd6e70cf2ad3d
* HeavyRankRuns2752.lean b5563e4536fabff95401f745d98e9436d4a0e17639b5afa219eda805814eb9da

These hashes serve only to check reproducibility of the offline
experiment. The new proof has no dependence on them.
