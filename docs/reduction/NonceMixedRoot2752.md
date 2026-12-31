# Mixed fill equality

This specializes the common root lemma of ReaderPhysicalCold2752
at 62e02bb5d with two banks as in ReaderPhysicalSynthetic2752
at eac0ad2db. In the Count namespace use

~~~lean
theorem mixedNode {p : P} {z w : Zeros p} {q g : Hash}
    {o : Owner p} {t : Fin 6} {i : Rank p t} {f r : Fill}
    (same : vectorAt p z q = vectorAt p w g)
    (l : AtRank q z o t i f) (u : AtRank g w o t i r)
    (e : ℕ) (he : e ≤ 7) : f.node q e = r.node g e
~~~

With d the Fin 8 of value 7−e, apply atRankValue to each side
using its actual packet table. Both table equations are reflexive.
Use congruence of the evaluation at o,t,d,i followed by wireLabel.
Since 7−d.val = e, the two projected triples agree.

For either fill the starting absorb is small by smallUnpack. The
second projection of smallWalk at degree e after seven steps is
therefore small. Expand the high concatenation into the sum of
the low 128 bits and the high word times 2^128. The sum is below
131 times 2^121, strictly less than 2^129. Thus the high word is
below two. Applying asTriple to limbsUnique on nodeOf recovers the
original triple from the common projection. For the root use e = 0,
so d = 7 regardless of the capture degree.
