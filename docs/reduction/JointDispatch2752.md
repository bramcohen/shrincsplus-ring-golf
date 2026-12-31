# Physical dispatch from scalar row costs

Fix a source S, case c, base data a with (a.flags b).map Dated.Flag.f =
labels b for b < 11, and menus m. Put A = Dated.fill q c a m, p =
Dated.inputs k q c A, table = Dated.tariff q m (c.2.2/4). For a live
edge from s at block b, its flag belongs to labels b by edgeFlags. Thus
the matrix block contains the matching fi by filledLabels, and is distinct.
Write n = s.2.2.1.val and d = (addr b s).change.

For an ordinary date require d in the keys of alternatives p b fi,
a RowCost S c phys b s d v, and g.w b s x ≤ scale b n * v x.
For the first date choose v indexed by code, require RowCost for each
code in the alternatives, and require v e x ≠ 0 only if the next change is
nextCode c.2.2 b e. Require g.w b s x ≤ scale b n times mixture with
sieveRate q (m fi.f) n and weight fun change => v change.1. In either
case allow the zero row separately. Call the resulting predicate Dispatch.
The hypotheses on fi can be universal over flags matching the address.

```lean
theorem dispatchDate (S : Source k q) (c : Case) (a : Dated.Data) (m : ℕ → Dated.Menu)
    (phys : PhysicalRow) (g : Program State) (b : ℕ) (s x : State)
    (hb : b < 11) (live : EdgeLive (supported S.family c) b s x)
    (shape : (a.flags b).map Dated.Flag.f = labels b) (marks : g.mark b s = mark b s)
    (h : Dispatch S c a m phys g b s) :
    PhysicalDate phys (Dated.quote (Dated.tariff q m (c.2.2/4)))
      (Dated.inputs k q c (Dated.fill q c a m)) g addr b s
```

Ordinary membership gives a source by source_of_change, then ordinaryDate.
At first use firstCode and edgeCounts to establish address and count limit.
Apply sieveFirst. Every ChangeSource contributes to the alternatives by
ChangeSource.entry, so modeStep applies with the test on that integer code.
Hence no witness over continuation vectors or physical step structures
needs to be provided by the arithmetic calculation.
