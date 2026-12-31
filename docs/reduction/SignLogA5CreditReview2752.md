# Owner ring bounds, callback credit and projected lower reports

## Ring bounds at d4e6409173

Verified with the additional digit bound. I also compared the local
reader, write and range lemmas at 817d999d9f. InRange.digit allows
34 at row 45, whose degree is 35. With sibling column zero and that
digit, the first unary reply with low and middle zero and high 131
has remainder 131 modulo 135. The stored value equals the excluded
endpoint 131·2^121. A guard match at that serial would be harmless.

The decoder uses byte 5 of 5160, hence address 5165, with alphabet
index (u/255/255)%255. It is the second guard nibble, bounded by 13.
read_digits moves it to byte 6 of addr 45, preserved by Frame.
The matching equation there at serial 34 cancels the common row
constant, then divides by 256 to give 64i+34 = 64sibling+digit.
Both columns are below 2049, so no wrap occurs. The two sides differ
modulo 64.

The reader's low 121 bits have maximum 2^121−1. Splitting the digit
at bit 7 between the middle and high words adds exactly D·2^121.
Seed has zero high word, hence even its unrestricted lower two words
give less than 131·2^121. A link resets the radix to 131. Only the
first link from the seed can therefore leave a value at least that
large, precisely at the forbidden sibling serial. Every final turn
has radix 131 and positive row width propagates it to the next row.

The last tracked cell begins at 8224+32·45 = 9664 and its last lane
at 9680. Distinct bases differ by at least 32 and a write uses only
offsets 0,8,16. Thus a match establishes its own bound and preserves
all the others. InRange.last uses guard digit plus 13, at most 35.
InRange.path covers the 44 sibling rows. The copy sends source
8288+32i to sibling index 4+i for i<44 and the guard to index 1.
The range argument is conditional on the actual row and copy witnesses.

## Callback credit at 0370f81388

Verified. Use the Word32 count before debit and the Word pad before
increment. Ready.more prevents wrap on decrement, and pad < 14 prevents
wrap on increment. One live slot and one unused refusal unit provide
138+12127 = 12265, enough for any terminal callback. With status zero
a non-draw spends at most 40+73+25 = 138 and preserves pad. A draw
cannot be screened, and the new pad must be below 14. It consumes
one slot and one refusal unit, exactly 12265 of credit. At pad 13 a
non-screened draw terminates with four, so it cannot resume at pad 14.

The two costs telescope separately. Agreement of the next counts and
pads follows from debit and refusals applied to equal replies, targets
and old pads. Only the resume case needs a continuation, with one
fewer slot. The limit is 158700000+169778 = 158869778 on each side.
This pays callbacks only. Four steps to the retry cut or 84845 for
packing, and the remaining traversal, must be funded separately.

## Projection at 817d999d9f

Verified as an implication from LowerReturns. I used the interface of
SignLogMatchedReturns2752 at a8d359b9f1, which must be available in
the integration tree. In AlignedAt use a fresh name for the selected
pair witness to avoid shadowing the hash f. Instantiate reports_of_matched
at h=f, v=x.v, target=y, base=baseAt x.p l, chosen=chosenAt x.p l,
and b=reportSteps l. Pass entry.req, path, report and cost in that order.
For zero keep the actual base prefix, result PC, register and room,
dropping TracePrefix. The list qs itself need not be empty. For one
supply qs in both list positions and identity for membership. SameCells
is already oriented from the chosen model to the physical endpoint.
The extra bank and source bounds can be discarded in this projection.

The quantifier on f follows Entry. Thus its instantiation at rowHash
leaves the prefix to s and x.v evaluated at x.h. At f=x.h the output
tuple instead supplies productOfReturns directly. The projection does
not construct simultaneous aligned runs for every f. That universal
producer and preservation of the entry reads remain real obligations.
