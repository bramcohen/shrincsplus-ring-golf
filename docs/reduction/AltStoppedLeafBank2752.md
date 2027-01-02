# Construct the bank at the actual top leaf return

The existing theorem `seek_of_tree` obtains
`out : LeafAll.Returned .sign h (seed128 sk) a L` from the actual leaf
call. For every `f < 412`, `HT3Coeff.returned out` gives
`HT3Coeff.Output L f (HT3Coeff.idealLeaf h (seed128 sk) f)`.
Rewrite `HT3Coeff.leaf_eq h sk hf` to use
`(evalWithAnswerFn h (Top.leaves sk)).getD f []`. This is the same
output hypothesis used on each leaf by `topBankOfBuilt`. Generalize
that theorem's proof over its output hypothesis, and keep
`topBankOfBuilt` as the original specialization. Taking the actual
outputs proves `TopBank L`; no second builder or endpoint is used.

For the lower bank assume `BootZero S` at the input `S` of the top
call. Each address in `[0x800000,0x806a50)` is outside the leaf
builder's groups and both saved words of the four entering
instructions. Apply `out.frame` for the builder and `call.frame` for
the entry. The inequalities classifying the address as outside the
groups are exactly those used in `startupOfBuilt`. They give
`BootZero L`, and `BootZero.lower` now proves `LowerBank .ht0 L`.
Consequently the seek witness can carry
`BootZero S → StartupBanks L` with its existing start, trace and
charges.

The installed root input is zero on this interval. Its layout uses
secret-key address 0, message address 48, signer data base 0xff6000,
and data length 40,960. Apply `BootZero.initial` to the exact
`tailEntry sk m`. The entry state `Signer.Entry.treeState` changes
only registers and PC. Applying the seek's bank consequence to this
input supplies `StartupBanks L`. At the return of `walk_status`,
`out.kept.bank` is exactly the bank frame from L, and
`StartupBanks.move` transports both fields to the actual returned
state. The arithmetic, ordered queries, output status and matched
simulation are unchanged.

The definitions and lemmas `BootZero`, `BootZero.initial`,
`BootZero.move`, `BootZero.lower`, `StartupBanks`, and
`StartupBanks.move` depend on the initial zero theorem and bank
predicates. Split this section before the old `startupOfBuilt` and
pool lemmas, whose import is only needed by the older traversal.
The actual leaf proof imports the first section.
