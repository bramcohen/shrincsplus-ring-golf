# RL-12. Stable reads for a fixed posterior seed

Fix the paid signing input, raw ticket, and the seed already
sampled on the flat posterior fiber. Work with an ordinary table
x on D. The aim is a frozen record that preserves both the paid
failure label on x and the posterior kernel at this seed.

Use the union of five read sets.

1. Retain the paid focused footprint on x. Its replacement
   preserves the paid failure function as well as the footprint.
   The policy may also carry the distinguished chain coordinates
   and other fixed protection in its extra field.
2. For each non-out, non-seed deep location, retain its packet
   computed from U at the seed and the quarter-masked x, if that
   packet is in D. Agreement on these cells gives equality of the
   masked hash values at those packets. For a query outside D
   both extensions are zero. On a quarter the mask is zero on
   both sides. Apply labels_eq to get the same U, hence the same
   deep packets and deep zeros. This preserves the read set itself
   and the common quarter address permutation.
3. Retain the source preimages under cellSwap of the paid
   focused footprint on the shifted table. The permutation is
   already common by step 2, so agreement there gives agreement
   on the shifted footprint. Focused replacement preserves the
   shifted decisions and footprint. Since both the footprint
   and its preimage permutation are unchanged, the source read
   set is unchanged as well.
4. Retain the cleaned top initial-leaf trace and its subsequent
   kept scan. On an initial-leaf query in D, agreement at the
   corresponding original cell gives agreement after cleanTab and
   extend. A masked query is zero on both sides, and a query
   outside D is zero on both sides. At an unclassified query the
   mixed hash uses only the common raw ticket. These are the
   pointwise premises of extra_scan_fixed. Its first result gives
   the same top pair and carry, and its second gives the same
   scan read set. The initial-leaf trace itself is unchanged by
   queryList_and_eval_eq. This proves stability of both parts of
   the top read set without assuming that the scan is unchanged.
5. Retain the framed message-coordinate set inside D. Its
   support is static and equality on it gives observedWords
   equality.

The union is stable under any change outside the original union.
Freeze the retained values and leave the other entries unspecified.
Use the ordinary focused replacement for LocalRows on paidBase.
Use the shifted decisions, cleaned carry and observed message
equalities for kernel_congr of every payload having the chosen
seed. This is the exact comparison needed by the rank transport
on the sampled seed/salt fiber.

The result compares two ordinary tables that agree on the
retained values. To apply it to Snapshot.reference, prove that
installing the raw ticket at reference key zero does not replace
a retained value by a different word. It suffices that the old
reference already has the corresponding raw coefficients, since
installation uses those words on coefficient requests and is
the identity elsewhere inside D. This is distinct from saying
the mixed hash is equal to the entire ordinary reference table.

This footprint only reads what these laws use. It does not give
a pointwise proof that any given installed cell remains free,
a comparison with the actual destination grid, or a concrete
tariff and receipt supply. Those requirements still belong to
the physical producer.
