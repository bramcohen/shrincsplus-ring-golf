# Removing duplicate image literals without changing a word

Spend 0 μG, save 128000 B after a 5029 B allowance, zero
seconds credited, medium proof and integration risk. This is
a source change to four files of S at 6263f64d0. It leaves the
instruction image, data image and lengths fixed. It is outside
the twenty sensitivity families of SourceStructure2752 at
f5ee41038 and the Alias29Eval and Alias29CachedRows sharing of
SizeTrades2752. Reprice it if another cut rewrites these files.

Run `python3 -I -B docs/reduction/scripts/ImageSharing2752.py SRC626`.
The script compares actual literals and prices only the replaced
characters. It does not verify a Lean submission.

| Change | Net B before allowance |
|---|---:|
| Share full words in Alias29Images, Alias29Blocks and Alias29Sections | 78563 |
| Extract shorter CODE definitions from the same words | 34675 |
| Remove redundant high zero digits in SignImage2752 | 19791 |

Define wordKeygen, wordSign and wordVerify as natural constants
in Alias29.Images before the nested namespaces. Use each as
the last argument of unpack 32 for the original 1357, 3322 and
1843 lengths. Use the same constant on the right of packedKeygen,
packedSign and packedVerify in Sections and packed in Hot.
For each word the original definitions have identical hexadecimal
digits. Unfolding the new definitions therefore restores the old
terms. In particular both sides of the code equality still have
a common argument after unfolding the old wrappers. Keep all
CodeAt, window and section checks.

For a CODE literal whose full hexadecimal string is an aligned
substring of a word, let j count digits to its right and d count
its digits. Use the expression

    (word >>> (4*j)) % 2^(4*d)

with shifts and exponent printed as decimal constants. The
sufficient natural number implication for this substitution is

    w = ((a * 2^b + x) * 2^s + z) → z < 2^s → x < 2^b →
      (w >>> s) % 2^b = x.

Indeed the quotient by 2^s drops precisely z by the remainder
bound and positivity. Taking the remainder modulo 2^b drops
the upper prefix a. Apply this with b = 4d and s = 4j. The
script checks each selected value and keeps the old literal
when cheaper. The substring need not identify the executing
PC. It is a way to write the very same Nat at a definition,
with the original placement theorem still checked at the real PC.

In SignImage2752 keep the list of 284 block arguments in the
same order. Express each Nat by hex with no redundant leading
zeros, including 0x0 for zero. The blocks function uses an
explicit w and n. Equality of Nat arguments gives equality
at every shift and of every BitVec.ofNat result. Keep program
and data hash checks on the reconstructed bytes. A generator
or tool that reads source text by fixed character offsets must
operate on the original input before this last formatting pass.
Time neutrality needs testing because large modular expressions
may be reduced more than once.

## A separate calibration inside Product steps

Run `python3 -I -B docs/reduction/scripts/StepReferences2752.py SRC626`.
Among the 33 retained Product cells a restricted scan finds
759 checkRange_of_cuts applications and 20541 named fast or
well-formedness leaf references. The tuple lines take 172842 B
and the cut application lines 140629 B. They are separate from
the one-line private declarations counted in S1. Within the
1564000 B Product Step sensitivity target, allow 96 B per
application for a replacement with generated cuts and a shared
proof constructor. There are 33 irregular groups. For example StepB2 at load 10,
width 16 starts with 33, 65, 91. Encode each positive difference
in one byte, two hex characters, in increasing order of significance.
The checker verifies the byte limit. Add 3330 characters for these
differences. This accounts for 237277 B of that target. Do not
add it again. By division with remainder at 256 the first digit
recovers the first difference and the quotient encodes the tail.
Induction and cumulative addition recover every original cut.
Use the explicit number of differences and require the final sum
to equal the original limit.

For positive stride r and final size n, start at zero. From a
start a < n take the next endpoint min n (a+r). The uncovered
length strictly decreases. The two half-open intervals from zero
to a and from a to this endpoint have disjoint union the enlarged
prefix. Inductively checkRange_join extends the certificate at
each step, with an empty base at zero. Use the original predicate
and recheck each interval, including the clipped last one. This
does not support replacing the leaf tests by an unchecked digest.

SRC626 is the src directory at 6263f64d0.
