# Freeze the actual helper injection before taking the owner average

For any contributing descriptor x let C be the toList of centersAt 44,
and G be x.guardPerm.toList. Each list has no repetitions. No element
of G is in C. Indeed paidOrder forces every member of the tuple to belong
to guardMin, and guardMin_spec excludes all centers. Thus

```lean
def roster (C G : List (Fin q)) : Fin C.length ⊕ Fin G.length → Fin q :=
  Sum.elim C.get G.get
theorem rosterInj (C G : List (Fin q)) (nc : C.Nodup) (ng : G.Nodup)
    (dis : ∀ i ∈ G, i ∉ C) : Function.Injective (roster C G)
```

by four cases on the two indices. Treat center and guard lengths
uniformly via an equality to n and h before applying this lemma.
The ith entry of listed is the actual column at list.get i, by
getD_eq_getElem and getElem_map. Hence for any x in a columnDraw sum
there is an injection f : Fin n ⊕ Fin h ↪ Fin q satisfying

```lean
List.ofFn (fun i => f (.inl i)) = C ∧
List.ofFn (fun i => f (.inr i)) = G ∧
t.1 = actualColumn k r ∧
∀ i, Sum.elim t.2.1 t.2.2 i = actualColumn k (a (f i))
```

The two list equalities determine f by ofFn injectivity. They permit
summing the same preGuard expression over a fixed finite type of
injections, filtering each part by these two equalities. Use
sum_comm and sum_eq_single for each descriptor to prove exact equality.
In particular the label choice is fixed in each part before averaging.
This argument pays no extra multiplicity, but subsequent estimates must
sum over the injections. Treating one injection as fixed for the entire
columnDraw would be invalid.
