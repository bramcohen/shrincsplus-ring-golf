# Agreement of lower leaf triples on the log image

## Approach

Use the group cuts carried by each completed leaf build. The legacy
batch agreement depends only on the two batch witnesses with equal
seed, tree and hash. Their outer execution traces can differ.

## Estimate

At one leaf compare its nine stored words. No replay of the builder
and no additional HASH instructions are needed.

## Proof

Take each cut at the same group. Its fixed frame preserves the two
seed words. Rewrite the tree and seed to common values and apply batch
agreement. The two storage guarantees carry the resulting word equality
to the completed builders. At group zero, leaf zero this proves equality
of the tagged first packet once the saved tree indices agree.
