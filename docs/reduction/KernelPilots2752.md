# Three unchanged-statement kernel pilots

Base 694d149ea. Use the rank estimates of LowBillKernel2752 at
6216bd8de, with two evaluations as in LowBillKernelPass2752.
These are prospective timings. Use separate namespaces so both
proofs can coexist. The c5 pilot imports the original data module
for sl5 only. Time the new declaration separately from its imports.
The two pool pilots use the same two imports as LateDirectPool4.
Compare individual declarations and include all new helper proofs.
No timing credit for reducing import work. Rank 3's proposed
histogram would change the aggOK conclusion, so omit it here.

## Rank 1, c5

For fixed A, l, p, z, acc, define keep d to be chainsA A d l p z acc
filtered by acc + gapA A (hiOfA A l) suffix ≤ MAXG. Evaluate it
instead by emitting the empty list exactly when acc plus the final
gap fits, then at positive depth scanning the old children in the
same order and prepending j to the child's kept suffixes. For any
predicate, filtering a scan is scanning the filtered child lists,
by induction on fuel using filter_append. Filtering a mapped cons
moves the cons into the predicate by filter_map_cons. The gap of
a cons adds the next gap and changes the endpoint to hiA A j,
which equals hiOfA A (j+1). Associativity moves that first gap
into acc. This proves the evaluator by induction on d, including
the leaf case. Apply the identical cons step at the admission
test for chunkA. Check equality with sl5 only on this evaluator.

## Rank 5, sum4_28_true

For true input expand uses only the false offer and remaining at
2,4,6,8. Set p to the false sum of offers. Evaluate p^20 once
and step three times by p^2. Each step is pow_add, giving p^22,
p^24,p^26. The original falling factorial and zero branch stay in
each term. Hence the four Int inputs to expand are unchanged.
Rewrite fastTariff by this identity before evaluation. At degree
28 only k=0 occurs and geom x 0=1 for every natural x. This last
identity follows by the zero and one branches and by cancellation
of x−1 for larger x. Keep the original signed sum and comparison.

## Rank 4, sum4_28_false

Use the opposite-sign observation of W22.T5 on the degree-28
column. At w within cap the initial axis for true output is the
negative of the false one. Above cap it is zero. Everything else
in expand is independent of output. Multiplication by the initial
factor also gives zero when the early guard fires. Thus at each
point the true tariff equals minus the false tariff within cap,
zero otherwise. A single list recursion returns a pair of signed
sums. For each tuple add mass times the false tariff to the first
and subtract that product from the second only within cap.
Induction on tuples gives both wrap expressions using geom x 0=1.
Take toNat after the fold, separately for each projection, and
run the original two digit checks. No digit bound on a subtotal
is needed.

## Predictions before transcription

Use 25% of 71.185 for c5 and 10% of 27.603 for the power case.
Use a separate 15% sensitivity on 27.603 for the axis pair.
Double for replay and round savings down to milliseconds. This
is a comparison of alternatives at the named declarations only.
No stacking with the corresponding K1, K3, T5 or GM schedules.
Stage 2 until matched measurements.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 11.6.4 W17.J1 | 2 | astra-w17 | KernelPilots2752 c5 | 0 | +6000 | −35.592 |
| 11.6.5 W17.J2 | 2 | astra-w17 | KernelPilots2752 sum4_28_true | 0 | +7000 | −5.520 |
| 11.6.5 W17.J3 | 2 | astra-w17 | KernelPilots2752 sum4_28_false | 0 | +8000 | −8.280 |

J1 is in SieveKeptPilot2752.lean. Its imported sl5 is the original literal. No original proof is used. Queue confirmation is pending.

J2 is in LatePowersPilot2752.lean. The rateEq function equality rewrites the partially applied reader before the closed check. Queue confirmation is pending.

J3 is in LateAxesPilot2752.lean. The same signed pair feeds the two rate projections. Queue confirmation is pending.

## Timing controls

If only module times are available, pair SieveKept, LatePowers and
LateAxes with suffixes Control2752 and Pilot2752 in one queued job.
Each control repeats just the corresponding original declaration
and proof with the pilot's header and a distinct namespace. The
whole original files also check other columns and would overstate
the savings. Compare only fresh module launches, excluding the
common import build. Record each axiom report. No new census row
or source credit for measurement-only controls outside the entry.

## Matched audit

Run python3 -I -B docs/reduction/scripts/KernelPilots2752.py.
Source-only output SHA256
b0f3bedb0de8b7699a6af4bc1c0fe0eaf7a688bf5121db67d500ddeff35a8b50.
It checks the original proof text against the control, pilot
statement text against the control, initial headers modulo
namespaces and one print command per theorem. The paired source
differences are +2649, +2235 and +2417 B for J1, J2 and J3.
These compare isolated modules. Keep the prior integration
reserves until measuring the combined source.

Optionally pass the completed control and pilot job directories
in that order. Require both jobs to have succeeded and check the
queue settings separately. The script requires matching source,
a nonempty compiled artifact, one log time and peak per module,
and exactly one permitted axiom report per theorem, including
multiline lists. Missing fresh logs cannot be scored. It prints
wall, user, system, peak bytes and the pilot minus control CPU
difference for compilation alone. The difference includes helper
proofs and system work. Comparator replay is unmeasured. Do not
double the result or count the old multi-proof module time.
The two jobs run separately and may have different load and
cache conditions. Repeat any marginal result under matched load.
