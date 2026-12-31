# Ordered ranks in the direct cache

Transcribe ReaderPhysicalNormalizedLists2752 at 09c3cd9b1
and NonceColumnsAudit2752 at 9a225f02b. In Count use the
following definition and statements.

~~~lean
def column {p : P} {t : Fin 6} (S : Finset (Rank p t)) (v : Rank p t → Alphabet) :=
  (S.sort (· ≤ ·)).map (fun i => wireLabel (v i))

theorem columnIndex {p : P} {t : Fin 6} (S : Finset (Rank p t))
    (v : Rank p t → Alphabet) :
    ∃ e : Fin (column S v).length ↪ Rank p t,
      ∀ j, e j ∈ S ∧ (column S v).get j = wireLabel (v (e j))

theorem columnEq {p : P} {t : Fin 6} {S T : Finset (Rank p t)}
    {v w : Rank p t → Alphabet} (same : S = T)
    (eq : ∀ i ∈ S, v i = w i) : column S v = column T w

def OrderedSlots (c : Cache) (p : P) (l : Width.Labels (width p) Alphabet) :=
  ∀ s : Slot, s.p = widen (packed p) → VariableSlot s →
    c.labels s = [] ∨ ∃ (o : Owner p) (t : Fin 6) (d : Fin 8)
      (S : Finset (Rank p t)), c.labels s = column S (l o t d)

theorem columnRanks {c : Cache} {p : P} {l : Width.Labels (width p) Alphabet}
    (slots : OrderedSlots c p l) : Extracts c p l
~~~

Map each column index to the sorted rank at the same natural
index using length_map. The sorted list has no repeats, so
equality of ranks implies equality of the indices. Membership
in S follows by mem_sort, and getElem_map gives the label.
For columnEq substitute T, then apply map congruence at each
member of the sorted list. For columnRanks use the decoded
witnesses and drop the membership part of columnIndex. When the
list is empty choose the first owner (each width has one), sector
zero and step zero. Eliminate each index of the empty list.
No step uses label injectivity or identifies sort with toList.
