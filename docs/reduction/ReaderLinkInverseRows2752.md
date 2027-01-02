# Inverse reader rows and the suffix carry

At each usable sample use Records with first and node evaluated
by paidLeafFirst and paidLeafNode on inverseAt. Use the empty
extension of inverseAt for W and keep the old signing pair. For a
direct cell W is unchanged by at_direct and word_at_cell. In
particular keyA, keyB, keyC are unchanged by induction on the
three direct key packets. Use shared with this record function
once for all packets and keys. Its population bound is unchanged
by shared_population, which is uniform in that function.

Fix a source Launch under the final hash and the sampled key.
Take an HT2 paidHit at d whose input tag is selected on the source
inverse table, and whose record matches that table. Suppose each
occupied tree address occurs in the signing footprint. Then on
every frame mate the same tag is selected by inverse_top_tag.
The same record matches by inverse_matched, block_matched and
inverse_matched in reverse. In particular stores_top yields
Stores on the mate, and every PaidTerminalNode witness gives
the corresponding node by stored_node_top. This includes the
source as a special case.

For s with s.2 = d, unfold Step.next at this successful tag. The
binder selects the very cylinder of the paidHit. select_of_success
and matching yield some b on both tables, so the predecessor
for suffix s agrees. Its tree index is s.1 + 512*s.2 < 512*412.
Use inverse_tau there and unfold Step.tag to identify suffix
tags. Now any HT1 paidHit for that suffix with the same coverage
and matching requirements transports by the identical direct
cell argument, giving Stores and terminal nodes at layer one.

A useful source of the coverage and match premises is a contained
signing trace with exact output words on its recorded queries.
The direct-word theorem changes final answers to ordinary answers,
then inverse_matched gives the source match. This only requires
containment on the occupied entries of each record. The existence
of such traces for actual packets is a separate obligation.
