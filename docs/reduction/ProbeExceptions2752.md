# Dense, exceptional and future probe rows

Keep the reference statements in Repair, with the last two in Repair.Future.

```lean
theorem denseTable : ∀ b : Fin 40, ∀ p : Fin 40, denseStep b.val p.val
theorem denseInitial : 64 * denseFee 0 0 ≤ scale
theorem omitBase : ∀ b : Fin 40, ∀ p : Fin 40, p.val > b.val ∨ omitFee 0 b.val p.val = scale ∨
    30 * ((relevant b.val).map (omitDue 0 b.val p.val)).sum ≤ 2048 * omitFee 0 b.val p.val
theorem omitTable : ∀ m : Fin 4, ∀ b : Fin 40, ∀ p : Fin 40, omitStep m.val b.val p.val
theorem omitInitial : ∀ m : Fin 5, 2 ≤ m.val →
    64 * omitFee m.val 0 0 ≤ m.val * scale
theorem wholeTable : ∀ b : Fin 62, ∀ p : Fin 62, wholeStep b.val p.val
theorem wholeInitial : 3700 * fee 0 0 ≤ scale
```

Use S = 2^48. Parameterize the token construction of
[OverlapRows](OverlapRows2752.md) by stride d and height h. List
the levels i < h with x from 0 through 2^i. The signed left endpoint
l stays (2x−1)2^(9−i), and z is the ceiling of (2x+1)2^(9−i)/d.
At state (b,p) first keep l < db+37 and b < z. For p ≤ b, eligibility
then says p = 0 or d(p−1)+37 ≤ l. Put T equal to the sum of the
weights times fees at (z,b+1) on this list. Each such successor is
later, with legal previous index. Use S at or past the horizon.

For dense and exceptional use d = 12, h = 10, horizon 40 and unit
weights. Dense uses the same increasing reachability induction from
(0,0) as the whole probes, with 225 marked states. All other fields
including p = 40 are S. At marked states use min(S, ceil(30T/2048)).
This supplies denseStep by the cap or the ceiling.

For exceptional set p > b fields to zero. Use every legal state.
Start with the same capped ceiling. To build layer m+1 use the maximum
of its own capped ceiling and the fee of layer m at (b+4,p).
Induct first on the layer and then on decreasing b in the new layer.
The layer read has legal p or is terminal. Both operands are at most
S. Unless the result is S the ceiling proves coverage and the second
operand proves the shift bound, exactly omitStep.

For future use d = 16, h = 7, horizon 62 and weight 15 at level 6,
one elsewhere. Set p > b fields to S. The same descending induction
with min(S, ceil(28T/2047)) supplies wholeStep. For each of the
three constructions check the initial bounds and all step propositions
again with decide +kernel.

Run scripts/ProbeExceptions2752.py on the frozen source directory.
It compares the full packed rows, including every padding field,
and all initial inequalities. The three output lines cover 13,484
fields and have SHA256
`027b6c62696858986468b75016bd3a8543d147b7008c59ea892ff7e63d648619`.
