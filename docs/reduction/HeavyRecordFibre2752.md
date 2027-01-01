# Use the tape images of actual passing pairs

Fix the passing set J for one code list. For a vector of record names
g and label i let W(g,i) be the image of the i-th tape over passing
pairs with these names. Membership supplies a pair, and every such
pair is covered. The owner's support condition holds on the image by
membership in the original live set. No cross-label independence is
claimed for this image. Enlarging to the product of these projections
uses the nonnegative tape mass bound from HeavyRecordRecovery.

For each g that occurs, take any representative pair. By HeavyRecordCarry
the labels on all its lanes agree with the labels of every pair giving
g, provided the forced sets agree. Thus for a read at one lane the
corresponding tape image fixes the direction to the value prescribed
by that history. This holds separately for every read. To certify a
run interval it suffices to supply at each date a lane read at that
date on the chosen label, or the separately fixed near bit. On each
such interval the pairwise fixed condition follows by equality to the
common bit. A site assertion on W also follows from its assertion for
all passing pairs giving g.

Take the label covers on these images, with each local read included
in its cover and the extra near date included when required. For the
latter use the representative trial's Observed and Near facts to
certify Bonus. The representative also gives pool membership. Apply
Owners.with_near using Recovery.grouped and the image inclusions.
This proves the record estimate required in Codes.Recorded for this
list, without supplying covers for combinations of names that do not
occur.
