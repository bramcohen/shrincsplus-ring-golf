# RL-18. Key, tree and opening for a paid tag

This specializes ReaderTagLeafProjection2752 and VisibleInstalledSource2752.
Use a tag record containing the raw top table, a spliced table on D,
a coin tape and the selector. Extra indices may be retained in the
ambient type B. For each tag use the clean hash extending cleanTab of
the spliced table by zero. Let p be normalized on the raw table and
that hash, defaulted to the pair (0,0). Use packetKey of the clean
hash and p for the public key even if normalization returned none.
The carry evaluates Top.markFor p on the slot component, regardless
of the other arguments.

Claim that if cleanTab x = cleanTab y then the resulting normalized
pair and public key at x are the same as those computed on the
ordinary uncleaned y. Indeed at any chain or tree query the
classifier implies low byte 0 or 4. Neither 3 nor the ring byte 231
is possible, so both cleaning operations preserve the answer at
that address. Outside D both answers are zero. In the mixed oracle
an unclassified query goes to the unchanged raw reference and a
classified query is a chain query, hence the whole mixed oracle is
unchanged. Every kept scan address is a tree query by scanTags and
treeList. Apply extra_scan_fixed to the equal mixed leaves and
these answers. For the common defaulted pair, classify_merge and
classify_repeat give tree queries at each of the three root cells.
Apply rootCells_packet_congr. In particular this reasoning handles
the failed scan without any claim that its public key is zero.
The cleaned-table premise holds for spliceMsg after phiShift by
cleanTab_spliceMsg followed by cleanTab_phiShift.

For each copy require a matching tag record, i.e. its raw table is
the member raw table, its cleaned table equals the cleaning of the
member table, and the coin tape is coinAt. The record fixes carry,
coins, public key and selector before any history responses. By the
comparison just proved and the definitional scanInput pair on
directRows, its public key is the installed packetKey. Assume that
the DirectData row's signing game and salt starts are the observed
game and head starts. Those signing fields survive directRows by
definition. These facts prove Transported, so visible_opening gives
tree and lookup agreement on the observed digest. The five inputs
and the billed result for every aligned feasible projection then
follow from installed_visible_source using the same paid family,
panelAgreement, nonemptiness and joint row test.

This does not construct the member correspondence or a DirectData
row from a posterior count. In particular equality with a separate
signing digest would need a further transport statement. The
opening here uses the digest in the supplied head on both sides.
