# Reachable whole probes and overlap prices

Use the Repair namespace and the same R(b), l and z as in
[Outside paths](OutsidePaths2752.md). An eligible token at p
satisfies p = 0 or l ≥ 16(p−1)+37 or z < p. Write E(b,p) for
the ordered eligible sublist of R(b). Let S = 2^48.

```lean
theorem wholeTable : ∀ b : Fin 62, ∀ p : Fin 62, wholeStep b.val p.val
theorem wholeInitial : 1000 * wholeFee 0 0 ≤ scale
```

Mark (0,0). At b increasing below 62, for each marked (b,p) mark
(z,b+1) for every token of E(b,p) with z below 62. This is exact
reachability by induction since z > b. In descending b assign S
outside the marks and beyond the horizon. At marks take the smaller
of S and the ceiling of 41 times the sum of successor fees divided
by 2048. Hence either the cap holds or multiplying by 2048 covers
the sum with coefficient 41. Checking the initial inequality is
a separate finite test. Retain the mask even on legal p ≤ b.
Without it (1,0) would cost 112773918479903 against the archived
successor fees, although the archived value is S.

In Repair.Units keep the existing test and fee interfaces.

```lean
theorem lookup : ∀ b p : Fin 62, p.val ≤ b.val →
    ix b p < nReps b ∧ ix b p < 8 ∧ rep b (ix b p) ≤ p.val
theorem start : ∀ m : Fin 21, fee m 0 0 = bill 0 m
theorem endCost : ∀ h : Fin 9, 1000000 * bill h 0 ≤ scale * cents h
theorem mono : ∀ h : Fin 9, ∀ m : Fin 21, bill h m ≤ bill h (m.val+1)
theorem advance : ∀ h : Fin 8, ∀ m : Fin 21,
    1795 * bill h (m.val+1) + 192 * bill h (m.val+2) + 32 * bill h (m.val+4) +
    16 * bill h (m.val+6) + 12 * bill h (m.val+12) ≤ 2047 * bill (h.val+1) m
```

Enumerate p from zero through b. Keep the first p of each distinct
E(b,p), in order. Index by the position of that list among distinct
lists. The representative is at most p. Enumeration finds at most
eight classes. For the representative r and m below 21, use S if
b+3m ≥ 62. Otherwise take the maximum of

* the ceiling of 26 times the sum of fee m z (b+1) over E(b,r)
  divided by 2047, and
* fee (m−t) (b+3t) r for t in 1,2,4,6,12 with t ≤ m.

Cap at S. All reads increase b strictly, and their previous indices
are legal since b+1 ≤ z and r ≤ b. Descending induction supplies
the rows and proves test by the cap or the six inequalities. Check
the original four test slices. Start bills at the unique cost row
for b = 0. Extend by S past 20. Each next row takes the ceiling of
the weighted sum in advance divided by 2047. Weights sum to 2047,
so these ceilings stay at most S. Check monotonicity and the nine
initial bounds independently. Use 3, 6 and 49 bits for indices,
representatives and amounts. Check the public statements in Lean
even though elaboration computes the proposals.

Run scripts/OverlapRows2752.py with the frozen source directory.
All 3844 whole fields, 456 representative rows of 21 fees each and
nine bill rows agree. The 3520 differences from the unrestricted
whole recurrence all lie outside the 324 marks. Output SHA256
`7eb8902c3855cd6406c4b21252261ba505c1a08759d7e0e2266f4310d0abad63`.
