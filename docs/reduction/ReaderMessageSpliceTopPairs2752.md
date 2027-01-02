# Message splicing preserves both normalized top pairs

Let two snapshots have identical raw coefficients. Suppose the completed
ordinary table of the second is a message splice of the first. Use the same
payload, owner, menu and measured seed. Then each normalized top pair,
reference and placed, agrees with its own value before the splice.

For the reference pair, express each normalized pair using
\`clean_pair_reference\`. The resulting hashes are the same since
\`cleanTab_spliceMsg\` removes the entire change and the raw coefficients agree.

For the placed pair, first compare the two reference hashes outside the message
coordinates. By \`reference_eq_extend\`, outside the domain both values are zero.
Inside the domain, the installation either overwrites a selected request with
the common raw coefficient or uses the ordinary table reply. A non-message
coordinate has the same ordinary reply by the splice formula, so the
reference replies agree in either case.

Rewrite both placed normalized pairs with
\`normalized_placed_eq_canonicalTagTopPair\`. By \`tau_shift_eq_reference\`, the
top tags come from the reference replies at the canonical top endpoints.
An endpoint has chain classification, whereas a message coordinate has
message classification. Thus the reference agreement shows that the tags
agree. Both scans now run the same program with those tags. By
\`TopReplay.treeList\` and \`TopReplay.scanTags\`, every query in the first reference
run has tree classification, so no query is a message coordinate. The
reference replies agree throughout the run. Applying the one-sided scan
agreement lemma gives equal scan results, hence equal normalized placed pairs.

The corresponding source marks are functions of these pairs. In particular,
if the original snapshot had equal placed and reference marks, the
off-window splice preserves that equality. The mismatch from
\`off_window_frame_mismatch\` therefore survives the equal-mark hypothesis
whenever the original live accepting instance has equal marks.
