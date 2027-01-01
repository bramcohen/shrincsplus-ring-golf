# Indexed owner reads

Fix the input array L before exposing the hash, the state t, position p,
width w and atom answers a. Assume the two loads at row(o,b,e) and
row(o,b,e)+32 represent L[4o+2b+e] componentwise for every owner o below
64 and bits b,e. Also assume the position readback, the ROM High
invariant and ReadsAtoms p f a.

For every k below halves(w), the first component of the physical
halfValue at (o,b,k) represents halfEnd a L w (2o+b) _ k. Indeed
the two nonce addresses are the ROM base plus 2k and 2k+1 by modular
addition of words, so half_read gives exactly the ordered tickets.
At e the serial is siteBase 1 (2(2o+b)+e). Apply chainRep to the two
loads with that ticket and arbitrary capture degree. The two resulting
quarterEnd representations feed chainRep again, with nonce zero and
parent serial siteBase 0 (2o+b). This proves the claim even when
different tickets yield equal individual endpoints.

Now for k below rootCount(w), root_read identifies the two selected
half indices by the same address equality. Thus the two physical
triples represent selectedPair a L w o k componentwise. Equal physical
pairs imply equal endpoints by uniqueness of the represented natural
number. For a successful tip, numberedTip therefore gives injectivity
of the physical pair function by composition of implications. This is
the DistinctPairs test restricted to this owner and cap, and tipUnique_iff
converts its universal closure to TipUnique. Applying tipRead to the
same two triples gives the label at each discovery index, so List.ofFn
congruence transfers the whole ordered tip list without sorting.
