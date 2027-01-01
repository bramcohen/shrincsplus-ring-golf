# The falling factors in Core.weights (6.2.2.13)

Take P = sites.foldl max 0. For d = 0,1 put fall P c u d 0 = 1
and fall P c u d (i+1) = fall P c u d i * (P ∸ (c+(i+d))*u).
Here d=0 means a compulsory arrival is already singled out. The
first extra is then discounted by c. In the free case d=1 the
first extra is singled out, so the remaining discounts start at c+1.

    theorem weightRows (K : Consts) (sites : List Nat) (c force : Nat) :
      weights K sites c force =
        if force ≠ 0 then (List.range K.arrivals).map (forcedRow K sites c force)
        else [(0,0,K.den)] :: (List.range K.arrivals).map (freeRow K sites c)

The forced row at i is the singleton (force,i,fall P c K.u 0 i *
(K.den / K.u^i)). At free row i, retain exactly the indexed sites
(p,j) with p > c*K.u and return

    (j+1, i, (p ∸ c*K.u) * (fall P c K.u 1 i *
               (K.order / (i+1)) * K.u^(K.arrivals-(i+1)))).

For either fold use the stronger invariant that after the first n
iterations the row accumulator is the initial list appended to the
map of these rows on range n and the running multiplier is fall at n.
The range successor decomposition adds exactly the displayed row and
one falling factor. In the free branch (i+1)−1=i. In particular the
free row with i+1 extras reads law index i, whereas the compulsory
row reads i for i extras. This statement involves no divisibility
and holds even for zero denominators under natural division.
