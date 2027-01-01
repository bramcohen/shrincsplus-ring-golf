# Check axiom reports in the integrated receipt sources

W21.200 at 8a706898c against 5748845e0. Compare the final name
component of each line beginning with theorem, lemma, private
theorem or private lemma with the #print axioms lines in its
own module. Among 76 changed Lean files, 307 such declarations
give 13 missing requests, all private. Add those requests in
the declaration namespace for HitUnique (six), PublicPhase
(four), TopFirst, TopPicks and TopWalk (one each). The proof
terms are unchanged. This checks report requests only. The
kernel output still has to come from the queue.
