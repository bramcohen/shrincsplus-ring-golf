# A5r HT coordinates and the short right edge

Work in UpperModel. Use one fixed load of packed WOTS triples per exterior.
Its first projection is the three high bits in order (first node least
significant). Its second is the concatenation of the three low 128-bit
pieces in the same order. Padding the domain of this function to 1024
requires no reads. Only actual tips appear in the port map.

```lean
abbrev Inputs := Fin 1024 → Fin 8 × Fin (2^384)

inductive Atom where
  | first (j : Fin 1024) (n : Fin 8)
  | again (j : Fin 1024) (n : Fin 8) (a : Ans)
  | merge (h : Fin 10) (j : Fin 1024) (x y : Label)

def number (k : Fin 3) : Ports k ↪ Atom

def Atom.cell {D : Finset Query} {p : Place} {k : Fin 3}
    (h : Header D (index k) p (digit p (index k)) (upperDigits p (index k)))
    (one : ∀ q : Query, q.1 = 0 → q ∈ D) (load : Inputs) :
    Atom ↪ (drawSplit h.draw).N
```

For k the zero-based HT layer and t = upperDigits p k.castSucc,
pack the one-block query as w + 2^64 t + 2^128 payload. The word w
is 256 kind + 4096 k + 65536 j + 2^28 h + 2^33 n + 2^40 flags.
Use the following fields, setting every unused field to zero.

* first uses kind 1, j, n, flags and payload from load j.
* again uses kind 9, j, n and payload a.toNat.
* merge uses kind 2, j, h and payload x.val + 2^128 y.val.

The header fits 64 bits, tree number fits 64 and payload fits 384.
Equality recovers the low word by residue then payload by division.
The disjoint fields recover the constructor and indices. Again recovers
the entire answer and merge recovers each label. This works for any load
since first has no payload argument. Packets.tree_row applies to w.
The tree address is precisely LogRows.decode at index k, expanded on
the three layers. Layer below 3 excludes KeyWord. Tag zero excludes
draws (tag 4) and messages (word 3). This proves the cell embedding.

Number a complete rank-r subtree at position j by the interval
[j 2^r,(j+1) 2^r). Merges have rank h+1 and start j 2^(h+1).
Tips have rank zero. For HT0/2 and deep HT1 tips the start equals the
leaf index. For HT1 shallow tips 960 ≤ leaf < 992 take start
960 + 2 (leaf - 960). In these rank-one blocks leave the second unit
unused. Thus every child start lies in its own interval, and its rank
is strictly smaller than that of the new merge. These facts prove
disjointness of the sum inclusions. At a double tip separate constructors
distinguish first and again, and the nonce fits in three bits.

HT0 and HT2 have two complete rank-eight children. HT1 has a complete
rank-nine left child and the following consecutive blocks on the right.

| start | rank | position | unit |
| --- | --- | --- | --- |
| 512 | 8 | 2 | deep |
| 768 | 7 | 6 | deep |
| 896 | 6 | 14 | deep |
| 960 | 6 | 15 | shallow |

Combine from the right, adding merges at (height,position) = (6,7),
(7,3), (8,1). The shallow block consists of five merge levels over
32 rank-one tips. In the heap these tips are 992 through 1023 and
subtracting 32 gives exactly the indicated leaf indices. The root
only draws offers, so combine the final two children without a merge.
This yields the same sum types as htZero, htOne and htTwo by reduction.
Compose number and Atom.cell to specialize model_events. Every read
equals the corresponding projected installed answer by extend_read,
fresh and the packet row. Machine order realization remains separate.

## Return interface

Use W8's SignLogCapMachine2752, with raw in place of oracleAt. Set
layer k to ht0, ht1 or ht2, so rowIndex (layer k) = index k. To avoid
transport of split spaces quantify over l : Layer with equality
rowIndex l = index k and eliminate the equality on a separate index.
The remaining UpperAt hypothesis at a fixed header, exterior and stage
is the existence of a fixed load and a fixed carry c : Fin (newCT i.val)
such that for each installed v, good root and clear overflow imply

```lean
Offers.Prepared (rowHash p l g) (basePlace p l) l c
  (fun j => rowHash p l g (packet i.val (digit p i) (upperDigits p i) (payload j)))
  ((tree.rootOf z).order i)
  (start (evalWithAnswerFn g (launch sk m)) (basePlace p l)
    (rowTarget sk m sa a (extend D ∅ u) p l) l)
```

Here i = rowIndex l, g = raw u v, z is the nondraw projection,
tree is the upper model on the composed embedding. A carry depending
on z alone also suffices. By packet_projected the draw function in this
formula equals the raw one. Apply Prepared.failure, fits_credit and
lower_miss to contradict a winning order in Works. Instantiate separately
at the three layers to make the index equality definitional. Along with
OwnerAt.works this supplies Installed by the four cases on i. Only the
actual prepared executions remain in this interface, with the same
top, pick and reference reach hypotheses as Installed.
