# Owner tip selection from the embedded bytes

## Approach

Use the order of disc for the constant true predicate. The two child
lists have the same length, and every pair selected from them agrees.
Prove an index formula once for arbitrary lists, before introducing
any reply values. Check the small embedded selector table against
this order, then move the table from startup to the search state.
This supplies the index part of the tip obligation in
SignLogCapChildFixedTree2752.md.

## Estimate and check

For each shell d the output has d pairs with first index d,
followed by d+1 pairs with second index d. Thus after m shells
there are m² pairs. Two lists of length five give 25 choices,
of which the half keeps 25, 17 or 15. The subsequent square sizes
625, 289 and 225 cover the tip lengths 616, 274 and 211, leaving
9, 15 and 14 spare pairs. Only the first 1232 bytes at 0xffb400
are used. Run the following check from the repository root.

    python3 -I -B docs/reduction/scripts/SignLogCapChildTipSelectors2752.py

The check compares all four prefixes against the actual payload
of SignImage2752.lean in little endian order. It does not assume
the byte limits in Menu.Table determine the order.

## Proof of the order

Define P(0) to be empty. Append the following to P(d) to form P(d+1).

    (d,0), ..., (d,d-1)
    (0,d), ..., (d,d)

Each coordinate is less than d+1. The prefix relation is transitive
in d and the length recurrence adds 2d+1 to d². Given lists X and
Y of length m, denote their elements by total functions X' and Y'
with arbitrary defaults outside the lists. For d ≤ m prove that
disc after 2d steps is P(d) mapped by (i,j) ↦ (X'(i),Y'(j)).
Induct on d. For the next two steps use the equations for newp.
Step 2d has X[d] and takes d entries of Y. Step 2d+1 has Y[d]
and takes d+1 entries of X. Neither filter removes an entry.
A prefix of length r in either list equals the map of its total
function on range r by list extensionality. Concatenate the maps.
For d=m this is the entire result at stopStep. Taking any cap c
up to m² gives a list of length c. At each live index below c use
the corresponding pair from P(25), since m ≤ 25 here.

## Reading the bytes

Flatten each pair of P(25) into two eight-bit entries. At index
2n+b for b < 2 read coordinate b by induction over the pair list.
Compare the first 1232 entries with the installed payload after
dropping 84 blocks of 256 bytes. Drop whole blocks before reduction,
as in SignMenuRun2752.lean, to avoid reducing the earlier bytes.
The two lists can be compared by Boolean equality followed by
reflection. Use initialState_sign_getByte_data and the data base
0xff6000 to move to the initial state. The startup high frame,
the launch equality, the high memory equations of pay, decode and
installation, and the Above frame of the owner prefix all preserve
the aligned words of those bytes. Thus selectByte at the search
state is the coordinate function on the requested range. The
quarter nonce address table k + w b is the same address as
w (0xffb400+2k+b) by modular addition.

## Live values

Inverting successful singleTip gives exactly five indexed values.
Inverting a successful unary step gives a successful child and
a map over that list, preserving length and order. Apply seven
times in the order 6 through 0 of Named.finish. This is the first
projection of walk, independent of the saved degree. Invert the
first successful square and apply the index formula with m=5.
Its coordinate pair gives the two nonce bytes for the quarter
calls. The result has the prescribed half length. Apply the same
seven-step argument to its half chain. For the last square apply
the index formula with this half length, using selectByte for
the two half indices. The mapped wide decoder followed by shrink
agrees with labelDec by shrink_widen. This proves the live tip
equation given equality of the named and executed packet replies
at each step. Only successful evaluations are inverted.
