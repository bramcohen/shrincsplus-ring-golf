# Recovering the bucket key and ordered root operands

Strengthen Directory on each of rows 2 and 3 with

    ∀ i, ∀ x ∈ items i, rootTag (s.getMem x) = i.

All lists start empty. Add low-word preservation to Reads. At an occupied
address the word lies in UsedRegion by the record address formula and
the row count. Hence Reads.region and Reads.high give this stronger
fact on the same domains as before. Directory.move transfers the key
by this equality regardless of the other ticket.

For an append on row j, apply Terminal.clear at every position in the
new counts using the final layout. LinkedAt.full gives equality of its
low word after commit to the low word before the helper. Since saveAway
only changes the frame, the intermediate table already has this equality.
On every old membership use that equality and the earlier key. On the
new singleton the low word at x8 is the low limb of the response by
Pending.fields and the free address equality. Its key is childTag by
definition. On the opposite row the list is unchanged. Transfer the
result through the frame save using Reads.high.

When selecting the root bucket, the supplier in row 2+n%2 has some
key i, and the selected list in row 2+(1−n%2) has precisely key i.
Retain the two row memberships and equality of low-word keys for
every remaining member. After a resume the supplier and step are the
same. Both low words are preserved by scan.out.off and unchangedAnswer,
and the list is a suffix. At a hit x14 is the low bit of the step.
For even n, x17 takes the supplier and x18 the member. For odd n
they exchange. Thus x17 belongs to row 2 and x18 to row 3 in both
cases and their packed values agree modulo 128. The comparison here
uses only the seven low bits of the payload. It is independent of
both the bucket link and the twin flag.
