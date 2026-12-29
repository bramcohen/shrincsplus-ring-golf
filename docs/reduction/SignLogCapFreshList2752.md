# Fresh root draws from the stopped child lists

Let the two raw child lengths be L and R. The first failed draw is at
s = min(2L, 2R+1). Earlier left draws have indices below (s+1)/2 and
earlier right draws below s/2. Those exact two truncations define the
root used by the order supplier.

At either draw, the physical index and both already installed prefixes
agree with the unsliced child lists. Distinctness of the current list
excludes the new label from its old prefix. Filtering a prefix gives
a sublist of the filtered child, so the extended bucket still contains
at most 256 records. A draw missing from the truncated list occurs only
at or beyond the stop, where no new callback can occur.
