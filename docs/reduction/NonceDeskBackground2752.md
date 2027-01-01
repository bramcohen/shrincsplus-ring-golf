# Ordinary menu background on the visible desk (R.12.2)

For any Menu V, seed and ordinary hash h the following identity holds
at every history and view, for q of low byte 255 or 3.

    rule (d.layer S h) es q v = some (h q)

Indeed membership in d.R would give byte 0, 4 or 231 by recorded_low.
Membership in d.upper would give 0 or 4 by upper_low. Both contradict
the stated alternatives. Use gate_none_low with the actual d.four
components. The same low byte is different from 1, 2 and 231, so
shape_disj excludes both deepAt and Form. In rule we reach layer.other
and in gateOther the absent gate returns the claimed background. The
same two exclusions give the Place equality by low_bg. This implements
the ordinary part of ReaderDeskCases2752 with no release hypothesis.

Apply ordinaryWord to every PaidCopy x. At padding use padQ_low,
at a frame use frame_eq and msg_low. In either case getD ignores
the suffix and returns ordinaryHash x.member q. Thus it suffices to
have a function back on tags giving ordinaryHash at padding and
a selector fib such that at (l,x.head.2 l) it returns ordinaryHash
at msg l.1 l.2. These two hypotheses imply the pads and frames fields
of Tests for all reached histories. They may even be restricted to
fresh occurrences. If padding lies outside D, ordinaryHash is the
common default by extend, and the padding condition disappears.
If inside, it is enough for equal tags to agree on the single
MemberTab coordinate at padding. This last agreement is a transport
obligation, separate from the ordinary layer identity. No agreement
between different ordinary tables at other coordinates is required.
With signs and words from NonceVisibleDesk2752 and a nonempty copy
index this gives PaidPaths by paidPaths_iff.
