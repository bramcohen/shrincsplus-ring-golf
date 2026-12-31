# Exact history sharing is too small on the area schedules

Fix a length, slope and side in AreaScalarCheck2752. At row zero
share the empty row. For positive e assign a class number to every
distinct pair of previous class and unit at e. Drop anchors a with
e≥a+D before the assignment. The class invariant is equality of
the whole unit sequence through e, by induction and injectivity of
the numbering on the observed pairs. Equal histories therefore
produce identical prefix arrays through e by the forward induction
in AreaScalarCheck. Each anchor still emits its own requested stops.
Since distinct histories stay distinct even after dropping anchors,
stop counting savings once all classes are singletons.

Run python3 -I -B docs/reduction/scripts/AreaTrie2752.py.
Stdout SHA256 699ba3aa1917c5b7cdd20de0fa9d45d6bf0ca4ceca0e8b16b4140dc744d49372.
The longest scan ends at e=64. Each avoided instance saves the two
side row charges of 10 μs and 3 μs per live read of either side,
twice. This gives just 5.058292 CPU s on mixed and 3.961376 on
regular 56 even with free lookup. At 10 μs per classification per
pass shared by both sides, 238352 and 188572 classifications leave
0.291252 and 0.189936 s. Reserve 16000 B for numbering, prefix
transport and dispatch if attempted. Reject both, with zero change
to the selected ledger. This limits exact history sharing only.
Different units can still induce equal rounded values.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 11.6.5 W17.AT60 | 2 | astra-w17 | AreaTrie2752 after A60, rejected | 0 | +16000 | −0.291252 |
| 11.6.5 W17.AT56 | 2 | astra-w17 | AreaTrie2752 after A56, rejected | 0 | +16000 | −0.189936 |
