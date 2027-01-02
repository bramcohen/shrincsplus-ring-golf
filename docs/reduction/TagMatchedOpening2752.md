# RL-18. Removing the abstract alignment premises

Fix the same' row count equality of ReaderConcreteKernel2752,
the liftedMemberTab2752 instance and e = freshAtMember. For
each eligible old member t and every suffix of length Q − 6 use
the copy with observed head H(e t) and game G(e t). Take its tag
to be a function of e t. Require this tag to decode to the following
record on the fresh row (or take the record itself as the tag).

* The raw field is row.2.1.1.
* The table is spliceMsg on row.2.2.1 with the dummy message cells.
* Coins are coinAt of the fresh row after stripping the prefix.
* The selector is the prescribed fresh selector.

Use winnerOrdered of posteriorData d e H A G for the installed
source. For every member, liftedPerm2752_raw gives raw equality.
The member's actual table is the transported table by the instance,
and stripPrefix leaves that coordinate untouched. Cleaning after
splicing therefore gives cleanTab of the actual member table.
The coin equality follows from liftedPerm2752_coin, since privateTape
ignores the extra prefix. Thus MemberAlignment holds. posteriorGame
and posteriorStart give ObservedRow by unfolding the preserved
signing fields. Apply tag_opening and the result of TagCleanOpening2752.
This works for all suffixes with a single tag function, including
any refinement that decodes to the same records.

On the stronger question of the signing digest, specialize
posteriorOpening at the ordinary hash. Equality of the signing
digest there to the second component of H(e t) implies equality
of the signing opening and the paid lookup. This last equality
of digests is an additional obligation. Neither the transport
nor this reduction establishes same', the positive selector law,
the response tests or the joint budget.
