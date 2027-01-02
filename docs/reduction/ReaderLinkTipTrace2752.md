# Exact tip pairs in a paid trace

Fix layer l, loaded inputs I at place p, and hash h. Write
F(j,n) for the first atom query loaded from I and A(j,n,x)
for its again atom query. On every trace qs from the paid heap
maintain the following invariant for each q in qs.

* The header is an internal join, with low 16 bits 512 plus
  4096 times the layer number, or the tag is 4.
* Otherwise there are j : Fin 1024 and n : Fin 8 with F(j,n)
  in qs and q equal to F(j,n) or A(j,n,h(F(j,n))).

The existential includes membership in this trace. In particular
an again query does not merely have a syntactically possible
predecessor. The first ask and its real word occur in this run.

The invariant is preserved by concatenation since either membership
inclusion preserves the witness. At a tip derive TipAt from the
phase, take Upper.leaf and Upper.nonce and use first_query. For
layers one and two the one extra call uses the answer to this very
first query, so second_query proves the second alternative. At
layer zero the extra list is empty. At matched, the join bit and
two applications of truncation to 16 bits discard the shifted
fields, leaving the stated header. Other phases have no calls.
Use taggedStep and induction on the early prefix to cover trail.

From the seek state replay commonSeek as in togetherPaid. At a miss
use the trail result alone. At a root append the callback, whose
low byte is 4 by the callback digit bound and the owner header.
Preservation composes, so the callback condition survives repeatAt.
In the more case concatenate the induction result on the strictly
smaller slots count. The inputs and h remain fixed throughout.
Only the first run is needed here, so the parallel peer output
of togetherPaid can be omitted.

Finally replay this finish against any paidHit at the same start
using replayed_hit. Its seen map records every occurrence by coverage.
Hence for a tip or repeat in the record, its canonical predecessor
is also recorded with the actual answer. The assertion applies
to discarded nonces as well as the successful tip.
