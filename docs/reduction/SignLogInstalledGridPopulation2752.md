# Constructing the installed population

Use SignerLog.sub on the W8 image. These are sufficient inputs for two
routes, both with the same loss and the same per-column retained score.

## Sampling and non-vacuity

Sampling.Pool uses one ticket per rational mass unit. Each raw table r
has mass 1 / (number of layouts) / (size of the fibre of r). Thus the
layout law is exact even when the fibres are unequal. The ordinary
assignment on D, the private coin ticket and any finite
nonempty spare population are independent. source_mean proves the
installed law. The public carrier also draws source leaf tickets with
weights T.p. The common readiness predicate is usable (F (T.key z)).
The source representation gives unit mass by applying it to the
constant one. The count of ineligible copies is exactly lostMass times
the population size. The source Laws bound lostMass by 2^(-160), so
a usable row exists. Neither eligibility nor the sample space is
conditioned on adversary success.

## Two routes to the same score

1. Assembly.transfer allows arbitrary column rearrangements preserving
   private coins and the usable tape. W2's remaining placement work on
   this route is the gate and service data, the column bijections with
   their readout equations, and Stable. Stable says that replacing
   scheduled ordinary words and the tape preserves the entire schedule
   function. The actual schedule is restricted to D before exchanging.
   Use installationSeed_ok from SignLogInstalledGridScope2752 for
   request_gen. This keeps scheduled reads off the raw addresses.
2. completeTransfer fixes a gate template on each usable exterior before
   drawing free words and suffix. W2 constructs their uniform product,
   refills the gate only on free cells in D, and applies a permutation
   for each fixed exterior. The schedule is independent of the new word
   array by construction. It is still adaptive in the suffix. This
   removes the Stable and high-seed premises from the exchange argument.

The second route needs Template.room. For each key, private coin value
and D-table, the number of usable copies asking for that atom before
exchange must be at most the number of physical copies of the atom in
the whole sample. The output is a full column permutation. Inject each
demand fibre into its supply fibre, then fix one additional usable point
at a time by swapping its current image with its prescribed image.
Both images have the same coin value and neither is an already fixed
image. This determines fallback on the unused portion without guessing
a conditional distribution there. The reordering can depend on the key.
No extra probability or machine cost is charged.

## Using the same copies for both counts

For a Background G on D = scope a extra take P = G.template with
installationSeed, scope_request and installationSeed_ok. Include the
union of the footprints of counted a sk over all sk in extra to obtain
the game coverage for Draw.keep_terminal by scope_extra. The remaining
coverage comes from scope_honest and scope_log.

* [Background.room](../../src/SignLogInstalledGridBackground2752.lean)
  supplies the capacity inequality for P if replacing the masked words
  leaves the mask unchanged at that column. This requires a proof about
  the sampled record. The separate free array in completeTransfer
  gives independence from that array only. The mask can still depend
  on the ordinary background.
* [Template.carrierTransfer](../../src/SignLogInstalledGridCarrier2752.lean)
  uses this room inequality. For each eligible record and column the
  spare index splits into a word on each free cell and a residual
  index. The common width is the product of the assignment counts.
  The swap exchanges just the intersection of D with the free cells,
  so a free address outside D also has a uniform word. Template.realize
  supplies the physical indices. Template.fibres supplies the free
  indices on the very same Draw. To retain its explicit tree and labels
  in downstream proofs, destruct Template.realize and use P.expanded
  with that fallback, as in the proof of Template.carrierTransfer.
* [writer_of_pack](../../src/SignLogInstalledGridBridge2752.lean) takes
  any such Draw and gives LastWriter from AtSign commonPack and honest
  coverage. Assembly.bridge packages the analogous result for route 1.

## Clock on a kept column

[Draw.keep_terminal](../../src/SignLogInstalledGridClock2752.lean)
uses the kept column's oracle and private tape. The hypotheses require
the actual keygen output to agree with the tag, at least six keygen
calls and at least 3115009 calls per successful sign. Draw.readback
provides success for every message on this column. Under the counted
win, under_exact permits the cap Q−2. The compiled cost plus keygen
fits in Q. The padded tree spends one step per ask and 3115008 idle
asks plus one step per sign, so its history fits in Q−6.
Draw.keep_done transfers the result to the service when its tree is
this tree and the walks agree at the endpoint. This does not prove
that all columns of one usable record have a common public key or that
the walks agree. The application must establish the tag and tree
identifications on the relevant columns.

## Remaining inputs and ownership

* W2 owns the reader placement argument. The outstanding instance for
  the second route is a template with the right service, including the
  live layer, labels and raw player tree, and either Template.room directly
  or a Background with the mask property above. Existence of a usable source leaf does not
  give the gate data. The older Alias29ColumnPrepare and
  Alias29ColumnFactory supply a top search schedule and replay.
  DrawResidualPrepare is a register computation. None provides these
  counts for the capped reader.
* W2 uses the same D for the continuation, request sites, honest
  footprints and physical data. W2's Draw.readback derives successful
  execution with its actual output on kept usable columns. W9's S11
  line must supply commonPack on the active sign step, including the
  service reply after applying the current grant. Then W2's
  Draw.signAgreement gives the required step equality.
* W12 owns SignerLog.sub.Completeness through Termination and
  LogCap.Local. This is an explicit premise on both routes.
* Integration needs the represented source and its Laws, and the
  separate reader source, path and price estimates on these same
  copies. The population results do not establish these estimates.
