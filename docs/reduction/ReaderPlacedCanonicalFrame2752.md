# Compare the placed signing digest at a canonical first frame

Use the placed posterior source to build the signing row. Its
accepted predicate is the placed source's Wins predicate, and its
mark is the mark of its normalized placed pair. In the frame for a
message's canonical first salt, the placed hash reads the observed
message word: chain placement preserves byte-three queries, and
the snapshot reference already reads that observed word there.

Suppose the placed signing mark agrees with the reference mark used
by the posterior decoder, and the measured frame is live. If the
word does not pick a place, both outputs are absent. If it picks
(p), then it is the canonical placed source first pick. At a
fitted and active such pick, the placed Wins predicate is equivalent
to measured keep. The existing digest and decoder characterizations
therefore give the same success bit. Both functions can only return
the observed word itself on success, so the outputs are equal.

An independent sufficient condition for mark agreement is equality
of the two normalized top input triples. Those triples determine
the entire top scan program. Each query along the placed evaluation
of that common scan is an unclassified tree read, so its reply is
unchanged by placement. Evaluate the common scan again at the
reference hash to obtain the same normalized pair and hence the same
mark. This reduces the mark obligation to top triple transport
without requiring agreement on every classified chain reply.
