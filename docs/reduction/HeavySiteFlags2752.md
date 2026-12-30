# The retained three-bit mask

RetainedContact §5 uses the selector in WorkerThreeEarlyPrices.used.
The older interior selector enabled is insufficient on its own.
For example j = 12, s = 14, t = 4, flag = 0 gives lag ten and
block distance two. The older selector drops t even though t < j.
No implication from a post-j miss flag to a pre-j miss is valid.

For the retained evaluation prepare 36 rows indexed by t. Keep the
full vector for t ≤ j or enabled(s/4,f,t), and use zero10 otherwise.
Read this list with the interior block argument zero, disabling its
second mask. This reproduces the post-j selector, including mixed
blocks. For full acquisition prices take f = 7. The rows are all
of length ten. Before j+10 a marker component used at lag 10 to 13
comes from t < j or a missing row, hence is zero by the pre-j vector
condition. The ready and active-lag arguments thus need only row
length and pre-j zeroes, independent of the interior tariff recurrence.

At block b a post-j paid slot t ≤ 35 was a miss, by dates membership
and the actual mask. It therefore writes bit zero at block t/4+1.
Each shift modulo eight preserves this bit for two more steps.
Consequently enabled holds at b with the physical incoming flag.
At an ordinary arrival lag at least ten excludes distance one.
Use 2 floor(f/2)+1, changing only the unused low bit. At a guard
s = 44, lag at least nine forces t ≤ 35. Of the preceding three
blocks only block eight can occur. Use 4 floor(f/4)+3. At either
head this replacement can only add enabled slots. Full prices also
use the preceding argument with no restriction on f because seven
has all three bits set. This argument does not require a free miss
to have a paid root.
