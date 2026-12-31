# Read an insertion witness at the physical owner return

Use AuditReaderNormalized2752 at 3d212e03b, birth witnesses,
steps 3 and 4. The common height can be arbitrary while collecting
slots. Read it at the reference height in the following lemma.

~~~lean
def Birth {p : P} {h : Height} (o : Owner p) (t : Fin 6)
    (i : Rank p t) (z : Slot h) :=
  ∃ u : Fin h.count, u.val = o.val ∧
    if ht : t.val < 2 then
      ∃ k : Fin 25, k.val = i.val ∧ z = halfSlot u ⟨t.val,ht⟩ k
    else
      z = quarterSlot u ⟨(t.val-2)/2,by omega⟩ ⟨(t.val-2)%2,by omega⟩
        (cell o (Nat.le_of_not_lt ht) i).2

theorem Snapshot.birthPresent {r : Snapshot p} (real : r.Realized sk q)
    (ret : r.Returns s) (born : Birth o t i z) (hot : Hot s z) :
    r.present o t i
~~~

By Fin.ext the slot owner is r.owner o. Both slot constructors
have exactly that first component. Apply Returns.flags backwards
and hot_iff forwards to obtain membership in r.kept. For a quarter
this is the definition of present. For a half let k be the given
physical byte and use k.val = i.val to transport the rank bound.
Factor the square-table proof from covered and generalize
linkedOfRecord to any pointer equal to the address of the half.
Apply it to that address itself. The same history and both ordered
childSlot equations apply even when this half was discarded.
Transport the rank back by Fin.ext. Thus every public or witnessed
dependency at a hot slot of the left terminal state is allowed
at any peer with the same present function. No equality of
selected pointers or of the two memories is needed for this step.
