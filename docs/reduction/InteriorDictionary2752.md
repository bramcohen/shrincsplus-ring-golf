# Reuse exact residue witnesses in Interior transport

The N supplier has 513 witness vectors of length 16, with only 87
distinct. The G supplier has 1,537 of length 32 with 259 distinct.
Use six and eight bits per component respectively. The largest indices
are 47 and 129. Use seven and nine bits per vector identifier.

In each of the two supplier namespaces add the following definitions.

```lean
def digit (w x i : Nat) : Nat := (x >>> (w*i)) % (2^w)
def expand (b n w dict len ids : Nat) : List (List Nat) :=
  (List.range len).map fun i =>
    let row := dict >>> (b*n*digit w ids i)
    (List.range n).map fun j => digit b row j

theorem expand_length (b n w dict len ids : Nat) :
    (expand b n w dict len ids).length = len
```

Unfold expand and apply List.length_map and List.length_range.
Store rows in order of first occurrence. Component j of row r is
stored at bit b(nr+j), so the extraction reads its original value.
The component and identifier bounds ensure disjoint fields. The
generator compares every reconstructed row with its original list.

The proof needs no trusted decoder. Keep the original cN and cG
statements, checks and residue starts. Use expand_length for the
residue intervals. By chunkOk_spec the accepted list at each offset
proves the existence of a dominating table row independently of how
the witness was proposed. Preserve the original joint and lag tables,
all twelve lag checks and both Certified conclusions. Thus all tariff
expressions remain unchanged, with zero μG difference. An empty
witness chunk alone proves no coverage, so keep the original lengths
64 or one, including the singleton endpoints.
