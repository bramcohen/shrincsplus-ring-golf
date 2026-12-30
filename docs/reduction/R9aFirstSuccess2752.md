# First raw success of a writer prefix

Work in Alias29.U2752.SignerLog.Reader.Replay. Call a reader plan
T sound at sk, m, h and salt when each failed i f has a place p
picked by T.word i under T.mark at which the corresponding visit
returns Sum.inl f. This is immediate for planOn and planOfIndexed.
It makes no assertion that every failure is charged.

Suppose the top returns a pair. For every i,

    T.scan.Missed i → ∀ p, pick T.mark (T.word i) = some p →
      ∃ f, evalWithAnswerFn h (visit sk m (salt i) (T.word i) p) = Sum.inl f

For a direct paid failure the pick identifies the same place by
option injection. Otherwise Missed supplies j < i with a paid
failure at u and equality of address sets. Membership of p in
its own set gives addrEq (Plan.stage l) p u. Apply sharedFailure
to this older failure and the current pick, even if i is inactive.

Take T = planOn rows or planOfIndexed rows. Let i be a winner
with every earlier index missed, pick p at i and retained p true.
The witness in rows and successful_iff show that the raw visit at i
succeeds. Every earlier pick fails by the preceding argument, so i
is the least raw success, independent of which successes are retained.

For a second plan at the same mark and words retaining any subset
of successful that contains p, its cells equal T.scan.cell through i.
At earlier indices either there is no pick or the failure above rules
out successful by successful_iff. Thus no smaller retained subset
can put a value there. At i both cells give the very same word.
In particular the maximal plan agrees through the winner. Nothing
is claimed about later cells or total retention counts.

The stronger pairwise invariant for EstablishedPhys cannot be inferred
from Plan.Past alone. For instance take a plan with empty retention,
every failed predicate true, a constant word picking p, and
fs = [(p,owner),(p,owner)]. Past 2 2 fs holds by using index zero
for both sources and a direct failure at each index. These records
overlap. The argument here uses only Missed and soundness.
