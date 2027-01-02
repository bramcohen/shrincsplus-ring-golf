# Keep the generic owner comparison separate from load 22

The selected Warm proof uses the local cold lane comparison and the two
TariffBookPaid branches. The proof of one specific load 22 receipt is a
different consumer. This is a narrower supplier step inside RP-1 while the
replacement date-seven checker is developed.

## Same arithmetic, narrower imports

For fixed frequency and admissible lane count, laneGrowth proves that the
quiet polynomial coefficient is at most the hot coefficient. Therefore the
hot-minus-quiet multiplier in coldMonotone is nonnegative. Comparing each
tariff factor on its original support and summing gives the same monotonicity
bound. readyUpper applies it to libraryEnvelope at each supported rank.
This argument takes the arbitrary load and admissibility hypotheses
already present in the general declarations. It needs no receipt at load 22.

Move these four declarations together into a module that imports Order,
Size, ChainRimStack and Library. The existing Monotone module can import
that core and still define receipt22 from Receipt22. Redirect the generic
ShiftGroup, ShiftGroupDigits, ShiftGroupPaid, ShiftGroupTerm, ShiftLite and
Sparse paths to the core. The old file and the declaration for the special
receipt stay available.

The generic ShiftGroup variants and ShiftLite need the unmuted and book
interfaces through OwnerLedger. Import OwnerUnmuted and OwnerBookMenu
directly. Their generic sum and tariff order proof remain the same.
ShiftWarm really uses componentCost and componentSum, so it retains the
OwnerLedger import. Other live paths can bring those suppliers back.
The paired closure measurement, not the text of the removed imports,
determines the actual size effect.

These are compatibility-preserving variants of the Monotone and
OwnerLedger cuts in OwnerCut2752 at 04f24da7c. They still keep both general
charge branches including at load 22. This stage changes neither
naturalDeck nor the exact proof contract needed to retire ShiftDeck from
both Warm and the forward invoice path.
