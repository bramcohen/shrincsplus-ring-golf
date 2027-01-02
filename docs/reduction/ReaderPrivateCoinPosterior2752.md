# Preserve the signing private coin in the posterior source law

The installed pool has a signing private-coin ticket as well as the
posterior slot. Its ticket is sampled independently before the
posterior decoder reads the raw and ordinary tables. The physical
readout uses the ticket's decoded signing coins, so a source law that
forgets it cannot justify an observable involving that readout.

Let (C) be precisely the installed ticket type for `coinSample a`,
and let (J=(S\times A)\times\mathrm{Fin}(L)) be the seed/salt and rank
type. Both are nonempty. Use the uniform draw on (C\times J) in the
measured base. The raw and ordinary table distributions are unchanged.
For given (b,x,c), reindex its decoder slot by `Marginal.slots` at
(b,x), leaving (c) fixed. The measured and installed original
source expectations now agree for arbitrary
(G(b,x,c,\mathrm{payload})). On each fixed raw table and ordinary
table both means reduce to the independent uniform mean over (C) and
the original slot. The raw-ticket and root prior agree as before. By
substituting the installed `coinSample.out` at the ticket projection,
this gives the same equality for observables of the actual private
signing coins, including any deterministic function of the installed
column source table and those coins.

For a measured record, let its extra retention predicate depend on the
ticket, seed and salt. Its ordinary snapshot completion ignores the
residual rank at these fixed values. Use rank transport at a fixed
canonical rank with those inputs. The whole-base permutation keeps
(b,x,c) and the seed/salt label and applies that rank permutation.
The inverse applies its inverse at exactly the same inputs.
Every base weight is unchanged because both the decorated coin and
ordinary table blocks are uniform. The service may recover its row
inputs from the same ticket as the installed population, and decodes
its posterior payload over the record's ordinary completion. This is
an equality of source laws with the signing coin, leaving tag choice,
observations of the installed gate, and transport of physical outputs
to their respective interfaces.
