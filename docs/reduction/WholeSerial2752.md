# Two CPUs inside one Lean process

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| WSR499 | 2 high | astra-w20 | WholeSerial2752.py 9 / 17 | 0 | +59392 | −169.20 |
| WSR283 | 2 high | astra-w20 | 10 / 17 | 0 | +59392 | −2199.60 |
| WSR529 | 2 high | astra-w20 | 9 / 13 | 0 | +59392 | +112.80 |
| WSR371 | 2 high | astra-w20 | 10 / 13 | 0 | +59392 | −1372.40 |

Replace WPT, with the same parent edits and split reserve.
Deltas are launches versus 517. Enforce an ordered list of
processes, one at a time. Give each two available CPUs.
This changes the timing model of WholeIsolated, WholeLimit
and WholeExternal. A single running process need not leave
one CPU idle. No timing or memory pass is claimed.

## Isolation rule

Use WholePrune2752, including its seven direct importers and
the additional proof obligations in its scope correction.
Keep the old maximum observation per name and raise C and E to
at least their observed failure peaks in WholeStatus2752.
A singleton is mandatory if its projected standalone screen
is at least 9 GiB in the broad test or 10 GiB in the narrow
test. Also isolate every ScalarCells and FullLowShape proof.
The 9 GiB test is preferred until actual certificate peaks
are known. Bound ordinary bundles by 17 or 13 GiB and 72 names.
In the latter case only singleton certificates may exceed 13.

Take the ready name of largest remaining path by WholeBundles
weight, ties by name. Start a fresh bundle if needed. When
filling one, defer a mandatory singleton or a name that
would exceed the limit. Keep newly available names eligible.
Close immediately after a singleton. Each first name consumes
a vertex, and accepted names have all parents earlier, so
induction on remaining vertices gives a topological order.
Check all 11974 names and every edge. Run bundles in index
order with a completion barrier. Even independent heavy
certificates cannot overlap. This is a proposed schedule
for the assembled project, separate from queue policy.

## Required two-core speed

Write L = 9.40 n seconds for n launches, modeled as serial,
B for total CPU seconds of bodies, and v for B divided by
body elapsed time. Assume no extra CPU work from scheduling.
Then L + B/v ≤ 36000 requires v ≥ B/(36000 − L).
If H of those CPU seconds are in the mandatory singletons,
the rest take at least (B−H)/2. Hence the singletons alone
must average at least H/(36000−L−(B−H)/2) effective cores.
Use only the placed portion of H. All unplaced seconds get
perfect overlap in that latter bound.

| Plan | Singletons | Peak B | L s | TR14 v | Flat v | Flat singleton v | Flat wall if singleton v = 1, best case |
|---|---:|---:|---:|---:|---:|---:|---:|
| WSR499 | 334 | 18252947456 | 4690.60 | 2.2005 | 1.9368 | 1.8195 | 44981.61 |
| WSR283 | 45 | 18253602816 | 2660.20 | 2.0665 | 1.8189 | 1.2070 | 37576.63 |
| WSR529 | 334 | 17018105856 | 4972.60 | 2.2205 | 1.9544 | 1.8676 | 45263.61 |
| WSR371 | 45 | 17018105856 | 3487.40 | 2.1190 | 1.8652 | 1.3541 | 38403.83 |

TR14 B = 68895.733065 s fails even at two cores in all rows
under this serial startup assumption. Flat B = 60640.995204 s,
H = 19941.022 or 9191.855 s. WSR499 has 1977.804796 CPU s
room at perfect two-core body utilization. Assigning C just
its failed 1870.90 s as extra work would leave 106.904796.
E already has its failed charge as a placeholder. Neither is
a successful price. Recheck what adapters cover before adding
any replacement. Further replay and actual thread memory are
unknown. The queue's single-thread records cannot establish v.
Multiple proofs inside an ordinary bundle do not imply that
one large numerical proof can use two CPUs.

## Reproduction

Run WholeSerial2752.py with the same arguments as WholePrune2752
and a fresh stem. The ordered TSV contains bundle ID, mandatory
singleton flag, projected peak B, raw bytes, prerequisite IDs
and members. SHA256 in table order

    6dec6e156cead8ed4c365b1f812dbd9e74e1b8278eab5486e9b5f5445a3a9e3d
    065040fa2ecd05390cbcabec89b58899ffa5f24e4ca6aaf07621317425c8ebd2
    1c5d8be6f5b6e6b3b075e03bd5c90ae06c35430b9f96032417580cc446e93340
    ee7430e3ae9124a485c666ceac7254148f0c2ef3a3c8dfab117c43911232311d
