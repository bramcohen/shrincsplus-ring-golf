# RS-35. Shared contexts in Uniform2752LateExactPrefixAll

The bundled source consists of 119 sections under the same parent
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.
A scan of four consecutive nonblank indented lines finds just one
exact duplicate, the four-line avgMono proof fragment, used twice.
Sharing this fragment by a theorem with explicit parameters costs
more than the eliminated copy. The substantial exact repetition is
in the contexts of the statements.

Open the parent once. For a block that uses a descendant, remove the
parent prefix from its namespace and matching end. For a block opening
the parent itself, delete that pair. Keep each section delimiting all
block-local declarations. Where consecutive blocks have identical
opens, noncomputability, heartbeat setting, variables and Prefix.Exact
namespace, share that context across their sections. Leave all other
contexts distinct. This procedure does not exchange two commands that
introduce mathematical declarations.

The invariant at each original declaration is that its namespace path,
ordered variable telescope, open names and options are unchanged.
Induct on blocks. The outer namespace contributes exactly the removed
prefix. In a shared run the common context is already present. Opening
the local section then appends its original remaining variables.
Closing it discards that suffix before the next block. Closing the
run discards the common environment. All earlier declarations are
available in the same order. Retain a separate nested scope wherever
the local settings differ. In particular RankMask must not leak into
an adjacent block.

Verify the transformation against the input by comparing the ordered
declaration bodies and their effective contexts. The Lean probe remains
necessary because of possible differences in name resolution, scoped
attributes, or section behavior. Only the changed source byte count and
standalone syntax-minification delta are direct measurements here.
An independent packing pass that already merges these sections could
reduce the incremental saving.
