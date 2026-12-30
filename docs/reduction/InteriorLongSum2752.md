# J3LongSum output contract

Target the nontriple payment on the [tuned grid](scripts/Uniform2752InteriorGrid.py). Let S = 2^224, U = 2^150 and D(i) = 91·26^i. Fix a load 4 ≤ q ≤ 28 and its actual capsOf q K. For each band B use its literal seven-entry row H[B,f] for earliest class f < 3. Use the same band lookup as the matrix inputs. The physical comparison needs the upper endpoint R of B. Check every additional sample assigned to B as well if certifying all 208 samples. Each lane must be tied to its actual (q,B,R), including lanes of equal rate reused across outputs.

## Statement to export

For every such lane, h < 8, f < 3 and z < 7, with C = {7a+z | f ≤ a ≤ 2}, prove in naturals

    Σ col∈C, mainH q R caps h col ≤ U · L
    256 · U · (L + A) ≤ 257 · H[B,f,z].

Here L is the decoded long total for precisely these indices. A is the compatible **short** contribution in the same units, supplied separately with

    Σ col∈C, Σ i=0..5, ceildiv (extraRef q R caps i h col) D(i) ≤ U · A.

Equivalently export the first inequality and the remaining capacity for A, with an explicit proof that 256·U·L ≤ 257·H before natural subtraction. For short payments supplied in original units E use 256·(U·L+E) ≤ 257·H. Giving each side the whole envelope would double the budget. The immediate corollary used downstream is

    256 · (Σ col∈C, HRef q R caps h col) ≤ 257 · H[B,f,z].

All functions here use [SieveUpperRef](../../src/Uniform2752InteriorBandSieveUpperRef.lean). An upper bound on the actual short bill may replace extraRef for physical payment alone. In that case state the corollary for that bill. No equality to the algorithm evaluated at smaller rates is required.

## Witness and proof

For i = 0,…,q with h ≥ min(i,7), let n = h − min(i,7). At fixed i,h,col cover partialRef(q,R,caps,i,n,col) by nonnegative key-group numerators N_g. Include the entire row sum over low. Use bestZero at i=0 and the running bestAt over gaps ≥ low otherwise, retaining the terminal maximum at h=7. Check total coverage of keys and preserve the running maximum at every split. For each output prove N_g ≤ D(i)·U·t_g for the actual decoded digit t_g. Thus the ceiling of partialRef/D(i) is at most U·Σ_g t_g. Sum the digits over groups, i and C **at fixed h and fixed R** to obtain L. Inactive i contribute zero. Decoding uses (word >> (64·lane)) mod 2^64 with a checked digit fit. Add the decoded values as Nat. No final packed-fit inference is valid. A zero H forces both contributions to vanish. Take maxima over h and samples only after combining the two sides.

## Consumers

* For a catalog with all its picks in C, freeze each legal marker choice at R for the whole physical band r ≤ R. Use [Batch.grid_item](../../src/Uniform2752InteriorBandGridItem.lean) at h = min(7,i+z′) for actual outgoing count z′. This z′ is independent of the near tag z. Use a Prices table zero outside C, with the gap stop above maxGap. Its long entry at a key and low is the selected best level divided by S·26^i. The [longBill](../../src/Uniform2752InteriorBandLongMass.lean) row supplies bins/91. The short entry includes its fee/91 and the menu maximum divided by S·26^i. Check the small and large premises of grid_item for the actual picks. The numerical output alone does not prove these premises.
* Consequently, for every h ≤ 7 and deletion bound b ≤ q, the sum of (table h i).bill for i ≤ b is at most (257/256)·H[B,f,z]/S. This is exactly the cap of [Catalog.grid_bill](../../src/Uniform2752InteriorBandGridBill.lean). Use support and the batch inequalities for its other premises. Keep the triple case separate.
* Feed the seven unchanged H entries to [FirstTerms.wmix](../../src/Uniform2752InteriorBandFirstTerms.lean). Nonnegative linearity gives the same factor at denominator 2^231. firstTerms takes componentwise maxima at the compressed counts. Divide the physical first-date rates and outgoing program weights by 257/256 once before PhysicalDate.first and restore that factor once on the total as in [InteriorHandoff](InteriorHandoff2752.md). The ceiling remains 2,233,210,306 ticks with 6,023,742 spare.
