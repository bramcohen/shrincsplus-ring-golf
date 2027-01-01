# Fixed values for the replacement table (R.14.1)

Specialize ReaderColumnRepair2752 to physical from NonceGenuineSwap2752.
For d : Menu V, seed S, salt A, h : Tables D, let H = extend D ∅ h,
O = d.ordinary S H and G = O.installedGate D sk sites raw S A. For
q : D outside freeP G.fams G.Δ G.sk prove

    physical sk sites raw (joinWords (S,A)) h q = G.T q.val.

On a matching index, use physical_hit. For a seed, decode at seedCell
by the seed form, then installed_seed with last word zero. For a salt
use installed_salt and saltWire. On unmatched coordinates physical_miss
reduces the left side to install, hence to O.table by restriction of H.

Two tables satisfying Place with identical parameters agree outside
N0 on nongenuine queries. For a deep decode, absence from Ndeep excludes
seed kind and forces the operands to equal gen. For a family decode
absence from N1 forces Presc. For neither decode use the background
clause. Thus when q is nongenuine the filter and O.placed, G.place
give the desired equality.

For genuine q apply installed_read. Salt would give a match with
saltPayload q since the low 64 bits are 2, the next 128 are the key
prefix by candA, and the final quotient fits by the salt bound. On a
nonsalt with no deep decode, answers is O.table. For a deep decode
of c, the shape gives q = deepQuery c and genuine_kind gives seed.
If the last operand is zero, the low byte 231 excludes Coef and candS
is the quotient by 2^383. Expanding Bottom.packet as in seed_gen gives
c.2.1.val. Hence c = seedCell sk c.1, contradicting no match. If the
last operand is nonzero the answer is the background, also O.table
because the low byte excludes every request. This proof uses the
existing gate even on domains missing some genuine addresses.
