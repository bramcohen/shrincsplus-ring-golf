# Sparse marked differences certified by one equality per row

At 7804c3cce the numerical declarations in B009 use markValue
with quickDiff b id. Use the row packing lemmas of Alias29FastValue
to certify a sparse list of signed coefficients. This replaces
the grid verification step of W19.36 at 4629d7368 and competes
with W19.45 at 6ea85fad6. It does not change any weight or
require expansion into alphabet faces. The data check works for
the three b values of the entire marked family.

## Statement

In Alias29.FastRows with Alias29FastValue and Alias29MarkRows
available, split a sparse row into positive and negative entries,
each a pair of position w and natural magnitude.

~~~lean
abbrev MarkSide := List (Nat × Nat)

def sidePack (s : MarkSide) : Nat :=
  (s.map fun t => t.2 <<< (rpWidth*t.1)).sum

def sideAt (s : MarkSide) (w : Nat) : Nat :=
  (s.map fun t => if t.1 = w then t.2 else 0).sum

def sideDot (s : MarkSide) (F : Nat → Nat) : Nat :=
  (s.map fun t => t.2 * F t.1).sum

def sideOK (n : Nat) (s : MarkSide) : Prop :=
  (∀ t ∈ s, t.1 < n) ∧ (s.map Prod.snd).sum < 2^24

theorem markRowDot (b x y z : Nat) (P M : MarkSide)
    (hp : sideOK (cap b+2) P) (hm : sideOK (cap b+2) M)
    (eq : rpPlus b id x y z + sidePack M =
          rpMinus b id x y z + sidePack P)
    (F : Nat → Nat) :
    total (fun w => mulTerm (quickDiff b id x y z w) (F w)) (cap b+2) =
      (sideDot P F : Int) - (sideDot M F : Int)
~~~

Here M is the magnitude of the negative side, so it moves to
the **left** of the checked equality. No ordering or uniqueness
hypothesis is required. Use List.all on positions for the
closed checker and recover the universal field by List.all_eq_true.

## Proof

Let n = cap b+2 and pack g = acc (fun w => g w <<< (rpWidth*w)) n.
A singleton at j < n packs as its magnitude shifted by rpWidth·j.
Prove this by induction on the length in acc, splitting j at
the final position. By list induction and rp_pack_add,
sidePack s = pack (sideAt s). The same proof with the singleton
weighted by F j gives

    sideDot s F = acc (fun w => sideAt s w * F w) n.

Each sideAt is at most its side's total magnitude. Equal positions
simply add. A position outside the range cannot be allowed, since
the singleton formula would fail.

Expand rp_even_eq and rp_odd_eq at id. Write E and O for the
four-term functions under their packs. By rp_cnt_lt and the guard
on rpAmount, every summand is below 2^24. Both functions vanish
at n by rp_amount_top. Hence rp_pack_shift applies to each,
and rp_pack_add gives

    rpPlus  b id x y z = pack (fun w => E w + O (w+1))
    rpMinus b id x y z = pack (fun w => O w + E (w+1)).

The existing rp_quick statement specializes to multi b, so the
last expansion must be used at id explicitly. Apply rp_pack_add
to both sides of eq. Every resulting coefficient is below
9·2^24 < 2^1700. By rp_digit at each w < n, rearranging in Int
gives

    E w + O (w+1) − O w − E (w+1) = sideAt P w − sideAt M w.

The left side is quickDiff b id x y z w. Expand the four
differences, use rp_canon and rp_amount_cast, then collect
the eight positive and eight negative terms. Multiply by F w,
use rp_mul to recover mulTerm even at zero, and sum over w
using rp_total_congr, rp_total_sub and rp_acc_cast. Substitute
the two sideDot identities. This proves markRowDot.

For a complete marked query set F w to the original product
of powers of markC, markA and markB at b,v,x,y,z,w. Apply the
lemma under the remaining three totals by rp_total_congr.
The row check is independent of the exponents, d, s and v.
Keep the original theorem statements. Use shared checked rows
once per b and rewrite before the numerical decision. Do not
decide the original equality again at each query.

## Data test

Run scripts/MarkStripe2752.py with python3 -I -B on the original
Alias29Alphabet.lean at 7804c3cce. The script checks its blob,
constructs the original histogram and shifts, extracts cnt and
builds the row words at width 1700. It then verifies the
cross-addition equalities from a serialized and decoded list.
This tests the reusable coefficient certificate, not the end
to end runtime of B009.

| b | Grid points | Row checks | Nonzero entries | Largest row mass | Payload B |
|---:|---:|---:|---:|---:|---:|
| 1 | 4096 | 512 | 1187 | 510 | 3610 |
| 2 | 10000 | 1000 | 2338 | 2890 | 7095 |
| 8 | 6561 | 729 | 1974 | 4050 | 5850 |

In x,y,z order write a length byte and two little-endian bytes
per entry. The upper four bits are w, the next bit is the
negative flag and the low eleven bits give the magnitude.
Pad each b to a multiple of four bytes, then use base85.
SHA-256 of the three strings with LF in table order is
`7f587c3b15082a8e5a9d79623251386ea59d62e38ef4026707b308d196355e95`.

The 16555 B payload would leave 9445 B of W19.36's 26000 B
allowance for code. Treat that as a target until measured.
There are 2241 row equalities for 20657 grid points. No CPU
credit follows from the ratio. The rpWidth constants and repeated
cnt evaluation could dominate. Test b=1 with a real MEval
consumer and include the import cost of Alias29FastValue. Keep
the current merged controls unchanged for attribution.
