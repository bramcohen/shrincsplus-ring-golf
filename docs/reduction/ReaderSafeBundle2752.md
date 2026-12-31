# W19.58 Generate the 28 SizeBundle constructors

At 315d20a4c the structure in Alias29SafetyBundle fixes the entire
order of the goals. The first nine fields require safeAt q 16 d for
d = 1 through 9. The last three require safeAt q u 10 for widths
16, 32 and 64. Use one shared command taking a literal q between 1
and 28 and generating the existing theorem safeNN : SizeBundle q
in the same namespace. NN is q padded to two decimal digits.

Apply the constructor and emit exactly those twelve goals in order.
Use Integer.Alias29CheckNN.sizeDuU, where D and U are unpadded
decimal d and u. For q ≥ 7 this constant directly proves the field.
For q ≤ 6 apply smallAt at the literal q,u,d to the same constant
as final argument. Supply the original three decisions with Width
unfolded in the second. All 72 such conversions remain individually
checked. The structure fields cover disjoint pairs, so generating
their stated order determines all 336 leaves without a separate
index table. Generate references as ordinary resolved constants
and let elaboration fail on a missing proof or a changed type.

Run python3 -I -B docs/reduction/scripts/ReaderSafeBundle2752.py.
It verifies every declaration byte for byte at the original axiom
print boundary in all nine Alias29Bundle modules. The declarations
alone total 21657 B with SHA256
ac3850e85f5453df53a1840146a4cddf237aaf0ce77e2340231ed0a3bf3addfa.
Keep the prints, imports and cover theorems. No bytes from Load,
Alias29Check internals, SS17 or the projection trees are included.
Reprice if another route drops the SizeBundle consumers. Reserve
14657 B for generated name conventions, shorter references, spacing,
macro code and invocations. Model −7000 B, +2 CPU s at about 6 ms
per field and 0 μG. Check combined minified bytes, elaboration,
kernel time, peak memory and printed axioms before adoption.
