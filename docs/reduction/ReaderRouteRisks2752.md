# Reader route risks before population assembly

Scope limited to the installed route inspected at 752b4c1cab and
8d620b0411. Leaf names follow docs/lean/checklist.toml. These are
paper findings. No build or resource estimates are claimed.

| Leaf | Finding | Repair |
|---|---|---|
| R.8 → R.13.2.2 | The population passes a bank inclusion where paidFocusedCalls expects a Calls base and signing input. The abstract tag constructor is unaffected. | Local wiring. Use the shared topCyl and paidLayer base of [#570](https://github.com/bramcohen/shrincsplus-ring-golf/pull/570). Still check observation agreement. |
| R.12 | Default panels inhabit the projection without alignment. Ordering preserves an arbitrary start shift. | Local source change in #570 pins salt and game before winnerOrdered. A new argument must identify the winner digest and establish visible sign and read consistency. |
| R.13.3 | Fee and hit are fields assumed by the wrapper. A tagged row and a priced action do not supply a common visible action. | New argument for the suffix comparison, balance and mark coverage in ReaderTagLeafProjection2752. Include all initial slots and handle the empty suffix. |
| R.13.2.2 → R.14.1 | Factoring through cleanTab permits dependence on a free seed packet. Posterior congruence requires carry equality separately. | New footprint argument for the chosen normalized scan. The marginal calculation itself is unaffected. |
| R.14.1 | installedGate.T duplicates a seed word, breaking allRows. Whole-cache invariance also fails for unrestricted owner reads. | Local change to physical only, with swaps in ReaderColumnInputs2752 and fixed proof in [#569](https://github.com/bramcohen/shrincsplus-ring-golf/pull/569). New argument for mask and shifted decisions. |
| R.13.4.4 → R.13.7 and R.14.2 | Winner evidence applies to the specified winner rows. A joint back witness for other rows does not transport automatically. | Instantiate the population on the pinned winner rows or prove transport of physical, readout and prior release on the same back. This needs a new argument if the rows differ. |

Keep installedGate and winnerData intact. First fix the shared calls
and row producer. Then prove mask and digest agreement on those
same rows before using the billing and population wrappers.
