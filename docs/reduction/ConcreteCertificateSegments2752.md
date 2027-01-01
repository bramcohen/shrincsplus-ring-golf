# Concrete signer sheet and segment data (RL-09)

Specialize certificate_reduced on g6m42/cert-asm b11d34574 at
sheet15Flow. It is the checked bridge from the numerical sheet
in Uniform2752.SignSheet15.

At key sk and message m, set D to certificate_domain sk. Use
the installed signer sub, which equals images2752 by
SignerLog.sub_eq, and treeK sk and markK sk at D. These functions
use the answers read by topTree sk. keyed_top_state identifies
treeK with the actual top return state. markK_eq identifies markK
with the actual top result's mark, including its none fallback.
keyed_top_packed supplies the relation at the same result on
both top success and failure. KeygenTie.model narrows the returned
pair of this top tree without adding any queries.

Let ready := readyOf sub sk (treeK sk) (markK sk). On a table g,
the five fields of CertificateSegments are respectively
fee0 sub sk ready at (m,g), stepFee sub sk ready at (m,g),
live0 sub sk ready at (m,g), nextLive sub sk ready at (m,g),
and kindAt sub sk (treeK sk) (markK sk) at (m,g). The scan index
and current level are passed through unchanged.

The resulting trace reduces to msgTrace sub sk (treeK sk)
(markK sk) m with zero inner data. For its fee and live fields,
the source definitions use the same segmentFee and segmentLive
recursions on the same initial and transition fields.
sheet_trace replaces the zero inner data by sheetInner
sheet15Flow on those fee and live fields.

Apply certificate_reduced at these two explicit choices. Keep
its eight proof premises at their specialized types: setup,
skip, fresh, replay, reader, joint source data, pair bound,
and offer edge. Existing clients still have the general
certificate_reduced signature as well as this installed
specialization.
