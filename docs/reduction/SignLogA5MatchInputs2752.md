# Paired inputs for a nonroot hit

Work at frame 1 < j < h.count, with Drawn c j n, two rows at k,
and two Deep.Outcome hits at offset r. Use the book after the
scans. Their linked input states differ from their respective
original inputs only at x1. In particular rowLink gives Row and
the five hash port equalities carry over verbatim. Hit.ready gives
PairReady on each actual output.

For either lane, Hit.lo and Hit.hi read records computed on the
linked input. Rewrite each record using Change.first to the scan
output. The indices of source and peer are below 2*h.count ≤ 128.
The supplier slot n/2 is live by fromCount. The peer slot k+r
is live by Hit.bound and otherCount. Thus both pointers can be
written as w (A child + 32*i) by Layout.address. For even n the
first pointer is the source at 2*j and the second is the peer at
2*j+1. For odd n the peer at 2*j comes first. Consequently the
two x17 registers agree and have At A c (2*j), and the two x18
registers agree and have At A c (2*j+1). These facts also give
both Target witnesses for the append, independently of the reply.

Use At.occupied and Book.frames.live.label on each left pointer.
The resulting pair equalities supply words two through five of
TopHash.pairWords. Word zero needs equality of the frame header
at framePtr j + 32, using Hit.ptr. Word one separately needs
equality at 0x2008. All further words are zero. Extensionality then
gives equality of OwnerMatched.request, even for arbitrary hashes.

For an open frame use Inventory.table twice. It suffices to assume
room on the left when the two limits agree, since the inventories
have the same START and length. The parent field is framePtr (j/2)
in both inventories. Equality of the parent descriptor at offset 8
identifies TopHash.modulus. Keep the left modulus witness and
replace only fit and modEq in the right table. No injectivity of
divisor is required. When j ≥ 4 the parent differs from the root
by frame_ne. The parent test for j = 2 or 3 instead selects the
indexed path. Header, tree, parent descriptor and limit agreement
are separate physical assumptions here, since the book alone
constrains neither the header nor the packet tree word.
