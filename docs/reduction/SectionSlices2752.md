# Reuse the image words for section constants

At fea56dd20 keep Alias29Images unchanged. In Alias29.Images.Sections
with the current opens use

```lean
def repack (xs : List (BitVec 32)) : Nat :=
  xs.foldr (fun x acc => x.toNat + (acc <<< 32)) 0

def packedKeygen : Nat := eval% (repack Keygen.code)
def packedSign : Nat := eval% (repack Sign.code)
def packedVerify : Nat := eval% (repack Verify.code)
def CODE_kg_start : Nat := eval% (slice packedKeygen 0 34)

theorem keygenCode : Keygen.image.code = unpack 32 1357 packedKeygen
theorem signCode : Sign.image.code = unpack 32 3322 packedSign
theorem verifyCode : Verify.image.code = unpack 32 1843 packedVerify
```

Repacking n unpacked words of a gives a modulo 2^(32n).
For zero this is zero. For a successor the first word contributes
a modulo 2^32. The suffix unpacks the quotient by 2^32 by addition
of shift counts. Apply induction to the suffix and shift it back by
32. The sum gives the next remainder by Euclidean division. All three
image literals fit their stated lengths. Thus the three packed values
are unchanged. Use the existing image equalities as kernel checks.

For a section at word offset o and length m in a packed image a,
slice is (a shifted right by 32o) modulo 2^(32m). Extract from
the first sectionAt occurrence for each name, keeping all sectionAt
proofs and their closed checks including every repeated use.
There are 119 uses of 82 names. Each of the old 82 numerals equals
every one of its corresponding slices, including shared routines.
The executable image source stays independent of these proposals.

Run scripts/SectionSlices2752.py from the root at fea56dd20 to compare
the old numerals directly. It checks all three unpack inputs and the
119 section equalities. The elaborator constructs only Nat literals.
No new trust in the evaluator is needed for the image or window proofs.

Output SHA256 `d47d4121561aa4804fd616a26474184043a1a7f3f12dfe3ce545a52ec4b61621`.

## The 22 hot windows

Apply the same identity at cab824e21 in Alias29.Images.Hot.
Keep the existing imports and add Mathlib.Tactic.Eval. There is
no need for the other section proofs here.

```lean
def packed := eval% (Sign.code.foldr (fun x a => x.toNat + (a <<< 32)) 0)
theorem hotWords : Sign.image.code = unpack 32 3322 packed := by
  simp only [Sign.image, Sign.code, packed]
```

The fold is exactly repack with the word list specialized before
evaluation. At n = 3322 the image input fits by the comparison above.
Use hotWords in all 22 codeWindow applications. The offsets, lengths
and symbolic execution checks stay unchanged. The previous literal
in Alias29Blocks equals the original Sign input in Alias29Images by
direct hexadecimal comparison. This is a third occurrence distinct
from both the executable and the old Sections literal.
