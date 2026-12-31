# Reproduce the retained quote declarations

W19.24 targets b24ab5a60, outside S. Replace only the sequences
of direction theorems in RetainedArithmetic01 through 18 and
the certificate and bucket sequences in RetainedConcrete. Keep
all module boundaries, namespace context, options, dates and
checking directions. Use a shared command elaborator emitting
ordinary declarations with explicit names accessible to later
modules. Preserve command order and separate heartbeat budgets,
and measure peak memory before selecting this design.

## Expansion rule

Enumerate endpoints 1,2,3,4,5,8,13,20,33. For each, enumerate
j in [0,36) then b in false,true order, omitting true at j < 4.
There are 68 rows per endpoint and two consecutive modules per
endpoint, with 34 rows apiece. The predecessor p is the previous
endpoint or zero at the start. Encode each module's alternating
upper and lower naturals in 33 little-endian bytes each, then
Python b85. The maximum observed bit length is 258, so 32 bytes
would lose data. There are 68 × 33 = 2244 bytes per module
before b85, a multiple of four. Division with remainder in
base 256 recovers every numeral exactly.

For a row e,j,b with pair h,l, instantiate the same two equalities

    (rates e j b).sharedQuote j true e = h
    (if (e : ℕ) = 1 then 0 else (rates e j b).sharedQuote j false p) = l

and use the original decide +kernel proofs. In Concrete, apply
from_checked to those same named proofs in each row, checking
the predecessor, validity after unfolding Raw.Valid, and delta
as before. In bucket e, the 72 cases follow the full product
order. The four missing cases are discharged by the original
contradiction with supported, so the generator need not supply
any extra quote. All other branches reference their matching
certificate. This yields precisely the existing interface to
the all theorem. No correctness proposition is delegated to
the generator. Kernel replay still has to succeed.

## Price

Run scripts/ReaderQuoteForms2752.py. It restores byte for byte
1224 direction declarations (222628 B), 612 certificate proofs
(117456 B), and nine bucket proofs (22044 B). The payload
occupies 50508 B with one LF per module and has SHA256
50764cb002d58a64cab649194d61989bb7110020eec16e84202f4d835062a478.

The gross reduction is 311620 B. Reserve 21620 B for syntax,
decoder, shared expansion code, imports, and calls. Model a net
290000 B reduction for 0 μG and +90 CPU seconds, about 49 ms per
declaration. Risk is high until timing confirms the command
expansion respects the intended resource limits. Returning to
literal proofs buys back this allowance. This is separate from
the Raw inputs, packed rank profiles and LawBox trees. Exclude
any duplicate shortening or removal of these same proof bodies.
