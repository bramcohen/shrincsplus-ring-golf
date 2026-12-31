# One signed traversal of the unmarked packed rows

W19.44 is a local alternative to regrouping the unmarked
checks. Retain the existing rpRow, rpEven, rpOdd, rpPlus and
rpMinus definitions at 315d20a4c. Replace the two rpSum scans
by one signed total. Compute one biased word at fixed x,y,z
before traversing w, then read one field per w.

## Statements in Alias29.FastRows

```lean
def bias (n : ℕ) := acc (fun w => (2^1699 : ℕ) <<< (rpWidth*w)) n

def signedRow (b x y z : ℕ) :=
  bias (cap b+2) + rpPlus b (multi b) x y z - rpMinus b (multi b) x y z

theorem signedRow_eq (b x y z w : ℕ) (hw : w < cap b+2) :
    (rpDigit (signedRow b x y z) w : ℤ) - 2^1699 =
      quickDiff b (multi b) x y z w

def signedCode (b s m k a c : ℕ) : ℤ :=
  let n := cap b+2
  total (fun x => total (fun y => total (fun z =>
    let u := signedRow b x y z
    total (fun w =>
      mulTerm ((rpDigit u w : ℤ) - 2^1699)
        (rpWeight b s m k a c (base^12) x y z w)) n) n) n) n

theorem signedCode_eq (b s m k a c : ℕ) :
    signedCode b s m k a c = code b s m k a c
```

## Proof

Put R=2^1700, H=R/2 and n=cap b+2. The plus and minus
words are sums of n fields e_i and o_i respectively, indexed
from zero at the low end. To get whole-word equalities, use
rp_even_eq, rp_odd_eq, rp_pack_shift and rp_pack_add as in
rp_plus_digit and rp_minus_digit, stopping before extraction.
The additional shifted top term is zero by rp_amount_top.
Every field is a sum of eight rpAmount values, so rp_amount_lt
gives e_i,o_i < 8·2^1690 < H.

Set u_i = H+e_i−o_i in the naturals. Then u_i<R and
u_i+o_i=H+e_i, including when e_i<o_i. Multiply by R^i and
sum. The packed u plus the minus word equals the bias plus
the plus word. Cancel the minus word by natural subtraction.
This proves the equality of the whole packed u with signedRow
and justifies the order of operations in the definition.
Subtracting the negative part before adding the bias could
truncate. By rp_digit the extracted value at w is u_w. Cast
to the integers and subtract H. Now use rp_quick for e_w−o_w
to finish signedRow_eq.

Use code_eq to rewrite code as value at base^12 and multi b.
Apply rp_total_congr four times, retaining the w bound, and
rewrite with signedRow_eq. Unfold rpWeight. Both sides now use
the same mulTerm, so a zero difference still avoids evaluating
the power product. Retain all original closed query statements.
Only their proofs need to transport through signedCode_eq.

## Pilot and price

Run scripts/ReaderEvalSigned2752.py with the S sizes.tsv
manifest identified in ReaderEvalProjection2752. It constructs
the even and odd words from the eight neighbors and compares
each biased field both with the two original fields and with
independently differenced prefix counts. All 27218 fields in
2970 rows matched. The signed field transcript SHA256 is
9a64fa75958814c51712a721a42ebd4b28ff1309202707bd499f7e68b08b24bf.

For the 396 query keys there are 278784 row uses and 2523920
field positions on one traversal. The two original scans visit
5047840 positions. The new scan still has 2003760 nonzero
products before any further optimization. Only 75 of 2970
rows vanish completely, so a recursive search for empty
regions is unnecessary for this design.

Budget +7500 B for the proof, implementation and transport
calls, 0 μG and no CPU credit before measuring a queued pilot.
Risk is medium because kernel sharing across the two original
scans can reduce the benefit, and retention of biased words
can increase peak memory. Treat this as an alternative to
W19.38–40 on the same traversal. W19.42 and W19.43 change
the upstream table construction and can be tested separately.
