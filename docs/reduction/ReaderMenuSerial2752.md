# Verifier bases for the two owner menu levels

Let A be the accepted digest, D the verifier ring fields, o the
verified seed, i the route bit at 0 and j the route bit at 1.
Both bits are below two. Since o < 64, the first two doubled columns
and both alternative columns are below 256, so taking residues modulo
2049 leaves them unchanged. Expanding Forward.address gives this table.

| level | own base | other base |
| --- | --- | --- |
| 0 | MenuMiss.parent o i | MenuMiss.parent o (1-i) |
| 1 | MenuMiss.serial o i j | MenuMiss.serial o i (1-j) |

Each entry denotes its 64-bit word. At both rows rowCap is 7, and
Forward.digit_le bounds the actual digit by 7. Unary.tag at 7 adds
1792 to the base. At row zero this gives MenuChain.pairTag with
nonce zero. At row one the result before the nonce is below 2^32.
For a nonce n < 5, shifting n by 32 produces a disjoint high part,
so bitwise OR equals addition, giving pairTag with nonce n.
All sums fit in a 64-bit word.

For a Loaded slot the input registers give precisely the two operand
triples. Substituting the own base and pair tag into specEnd from
ReaderOwnerChain2752 gives RingWalk.parent equal to nodeOf the
current root load. For the opposite slot substitute the other base,
the actual digit and its recorded mark into specSaved. This gives
the sibling unary result equal to that opposite root load, independent
of its input operands or nonce. At either row, take a function P from
the two bits to the actual slot pointers. Given the chosen root at
P(bit) and the sibling result at P(1-bit), RingWalk.ordered returns
the two roots at P(0), P(1) in that order. This follows by the two
possible values of the route bit.
