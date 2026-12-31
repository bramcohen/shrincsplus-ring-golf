# First cone by a bounded table

Work in Joint.History with w : ι → ℚ and decidable equality on ι.
The insertion rule is

    insertOrd (w : ι → ℚ) (j : ℕ) (S : Finset ι) (x : ι) (hx : x ∉ S) :
      ordSum w (j+1) (insert x S) =
        ordSum w (j+1) S + ((j : ℚ)+1) * w x * ordSum w j S

For j = 0 split off the new first choice. For j+1 split off x again.
For y in S the residual set is insert x (S.erase y). Apply the preceding
degree identity on this set. The old terms reconstruct degree j+2 on S.
The correction sums to (j+1) w(x) times degree j+1 on S. The x-first
term adds one more copy. No divisions or positivity hypotheses enter here.

Make a list of degrees 0 through k. Start at the empty set and fold over
S.toList, replacing degree zero by one and each positive degree by the
right hand side above using the old list. Induction on a duplicate-free
list gives ordSum in every cell. Write poly w k S for cell k. This uses
k times the number of markers many rational updates (list indexing has
additional traversal cost).

    seqExact (A : Finset Arc) (c k : ℕ) (hk : k ≤ 28) (S : Finset Marker) :
      (∑ x, seqMass A c k S x) = poly (weight (gaps A)) k S / denominator c k

Restrict to the image of supported tuples under toSeq. A nonzero term
has length k, and its underlying function is supported and injective,
hence lies over that image. The embedding is injective there by projecting
the sigma field. Factor out the denominator and use supported_sum.
This also works at zero denominator in Lean's total division.

    firstExact (d : Recipe k q) (a : Bucket q) (r : Ticket)
        (facts : d.raw.triple = false → d.FirstFacts a r) :
        (∑ x, d.firstMass a x) = firstBill d a

Here firstBill is one for triples by orderExact on the empty set. Otherwise
use seqExact on the occupied set at date+1 with facts.short. This removes
the full marker tuple sum from the joint histogram. The outer average
over draws and the ledger inequalities remain open.
