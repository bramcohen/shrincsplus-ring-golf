# Birth certificates in the left owner traversal

Use Ledger of SignLogRetainedLedger2752 with B indexed by the fixed left
oracle q, place p, height h and row bases A. A certificate for row j and
ordinal i has pre-counts c with i = c j and post-counts bump c j 1.

## Internal nodes

Keep MatchedRow, Drawn and Fixed at the successful comparison cut s.
These give the two child addresses by Layout.operands, the equality of
tags by Hit.same, and the header and tree words from Fixed. Retain the
installed modulus as the actual 64-bit zero extension of the low 32 bits
of the row modulus. At setup this is congruence on innerAt.modulus.
Transfer.words preserves the frame word at offset 8 hence also the
modulus at offset 12. For the parent of j use row j/2. Store the
Matched.Table at the cut. Its fit bound m ≤ 2^19 ensures the divisor
word determines m exactly.

Keep a state v with HT3.Matched.Record s v (q (OwnerMatched.request s)) m
at the free slot, Retains from s to the post-state for the old records,
and RowCopy from v to the post-state at the free slot. On the deep
branch retain the particular table and WriteAt from MatchedRow.run
before the existential reply in Returned.write erases the oracle.
WriteAt.apart and WriteAt.prior give Retains, and v is the post-state.

At rows 2 and 3 the modulus is 128. Use Layout.childTable and take v
at Pending.fields. Pending.prior preserves every old slot. The indexed
commit writes only the terminal link and frame. Terminal.clear and
LinkedAt.before preserve both values, both child links and the label
of every occupied slot, including the new one. A link through a former
record can modify its flag only. Compose these equalities to obtain
the same certificate as in the deep case.

## Tips

Store AtTip and Layout, the two ticket fields OfferAt, and the actual
OwnerMenu.Back and Result at that ordinal. The entry identifies the
owner as j − h.count. The cached root reply is the left oracle applied
to Menu.rootRequest on those same states. Keep the Back and Done
witnesses at commitPair because Result alone need not connect the cache
read to the prefix of the call. Use Layout.apart and Append.prior for
the old observations. The new slot is read directly from Result.
Identifying ring chains on hits still needs the producing cache history.

At each insertion apply Ledger.insert. Pass Ledger unchanged through
the remaining cursor steps by Ledger.move and Retains.same. This
invariant is for the left execution only. No equality of two oracle
functions follows from the paired execution.
