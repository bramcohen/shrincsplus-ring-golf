# Warm owner sums on the general tariff interface

This stage preserves the current checked deck. It cuts its route through
the specialized FullGrid bills. The old twenty-two load declarations stay
available in their original wrapper modules.

## Integer owner calculation

For fixed load, age and frequency, ownerPrice is a sum of linear terms
in the tariff. The coefficients are natural numbers, including the
natural difference of the hot and quiet lane words. For ownerSum, move
the mask-weighted finite sum inside the four owner sums. At one cell the
mask weight distributes into the two tariff terms. This proves exactly
the existing ownerSum equation. For ownerPriceBound, the rational
difference of the hot and quiet words is at most the cast of their
truncated natural difference. If the quiet word is larger, the rational
difference is nonpositive. Otherwise the cast subtraction identity
proves equality. Positivity of the accompanying factor gives the
existing rational upper bound at the same tariff and scale.

Move laneWord, OwnerFee, ownerPrice, ownerPriceBound, gridUnit and
ownerSum to the general owner-price file. Retain the original theorem
and constant names. The full grid imports that file through its legacy
wrapper. ShiftPool needs the general finite sum identity, not the
gridMerge or mergedBill arguments. Redirect its import accordingly.

## Generic shape comparison

For a Possible profile, envelopeSizes preserves the total occurrence
count and the hot count in its upper profile. liftOwner preserves
the hot and quiet terms and uses coefficient order on the remaining
cold factor. legalFlag and legalFlagOf carry the valid support for the
existing tariff book. These statements quantified arbitrary loads
already. Move them to a common profile module with the general owner
price and Upper inputs. Leave envelopeValue, flagTotal and flagPrice
with the FullGrid proof.

OwnerFamily needs the general shape comparisons and the existing
oneDirect and reachableLookup inequalities, so it imports the profile
and HotPaid interfaces. OwnerBookMenu separately requires Bulk for
panelByCell. No witness is dropped. In particular the allowed marks,
lane sizes and range cut are the same before and after the import
change, and the physical terminal proof still checks the original
nonnegative tariff. This specializes the OwnerCut2752 plan at
04f24da7c to source that can keep both existing routes buildable.

Although this stage factors generic proof from FullGrid, code paths
outside the two selected routes can still return the old supplier.
Charge only the measured paired difference.
