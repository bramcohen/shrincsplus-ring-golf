# Eligibility moves with the readout away from a leaf (R.13.4.4)

Fix raw and a place p. Define RelatedUpper raw p h g by

* mixed raw h and mixed raw g agree on the query list of allTrees 0 at
  mixed raw h,
* h q = g q for every Direct q with Away p q.

Theorem EligiblePaid.moveAway : EligiblePaid raw h x → RelatedUpper raw p h g →
∃ y : Paid, y.p = x.p ∧ EligiblePaid raw g y ∧
(result x .ht0).2.2 = (result y .ht0).2.2.

## Two installed draws

For usable draws over direct data, with the same readout base and physical
hashes equal on Away p in D, directRaw gives the same raw table.
DirectGate.read transports ordinary direct answers through both draws.
To compare the schedules, for either ordinary H with physical hash w,
mixed raw H and mixed raw w agree on the former's allTrees query list.
At unclassified queries this is definitional. At classified queries it
is TopReplay.scheduled from the attachment and Keeps. UpperWalk.onList
then identifies the two lists. The two physical mixed functions coincide
by mixEq. Compose the pointwise equalities using the list identifications.
This proves RelatedUpper. In particular the two ordinary lists coincide
and firstTree plus evalList identifies the two layerLeaves computations.

## Building a new paid witness

For x eligible on the left, put b q = g q if Direct q and ¬ Away p q,
and b q = x.h q otherwise. Thus b agrees with x.h on Away p. It gives
the right ordinary answer on every direct query by RelatedUpper and
the direct-read field of eligibility. The root for x.sk on b still
returns x.roots by root_common, since all common queries have no row.
Use firstPaid with x.m, x.a and x.selected's pick to get y with TopBank,
the same place and key, and hash firstHash x.sk x.m b x.a.

At every common query y.h agrees with x.h, since firstHash leaves
non-tag-3 words alone. So the top leaves and fullPass are unchanged
by qall_leaves_common and scan_common. Every search public query is
direct and away, hence unchanged too. Coefficient requests have byte 1,
so neither modification touches them. Classified chain requests cannot
be direct and have byte 0 or 4, hence are unchanged. Consequently the
left Scheduled assertion transports unchanged to y.h. For the right
Scheduled assertion use the identical lists and the equality of the
mixed answers at classified entries, where the mixed answer is precisely
the ordinary answer. The transported layerLeaves equality and direct
reads complete RingBackground raw g y.

## Carry and cut

In the one-sided ring induction only the fullPass equality, the
coefficients, scheduling against the same background, and agreement on
SearchPublic were used once past the launch. Factor this version out of
ringAcrossEntry. Run it using the left schedule for both and the new
TopBank launch on the right. The failure contradiction is unchanged.
In the successful case take the three right searches from ringSearches
and apply the same entry comparison in order ht2, ht1, ht0, passing
the projection of each previous equality as the next input. This returns
both a real right cut and the final carry equality. Combine with the
right RingBackground to finish moveAway.

Finally a left active ordered cache gives higher by checkedSome, hence
an eligible paid witness for offerInputs. Transport it as above.
The right witness gives higher, and offerCarry_eq on both sides and
Fin.ext give equality of the two start arguments. This is OwnerTransport
and proves DirectAgreement for those inputs. No statement about inactive
higher tests, or arbitrary given owner inputs, is needed.
