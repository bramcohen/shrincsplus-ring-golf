# Physical sources in ascending verifier order

Write k = profileIndex r.a = profile x.p. A group g has verifier
start J and width W. Its physical start C satisfies C+W+J = 36.
The following table gives C and W, with c = k%2 and b = k/2.

| g | C | W |
|---|---|---|
| owner | 32-c-b | 4+c+b |
| HT0 | 24-c-b | 8 |
| HT1 | 15-b | 9-c |
| HT2 | 7-b | 8 |
| HT3 | 0 | 7-b |

These follow by substituting the four possible profiles. At local
offset m < W take q = W-1-m. Then slot(C+q) has value J+m and
hence is exactly the requested index j. For HT3 the source at q
is the two words at HT3.ptr (HT3.sibling leaf (m+1)) in d.
For a lower layer it is the two words at Lower.sibling with the
same m+1 in the prior's first state and with the prior's pair links.
At the owner q = top-m, so this is OwnerPath.sibling at m in the
callback output. The callback's trail and separation give the same
two words at its input. Thus for each of the 36 slots o.val j is the
natural value of that memory pair, before any wire-field quotient.
This covers the last handoff of the first four groups as well as
the internal edges. There is no handoff for HT3.
