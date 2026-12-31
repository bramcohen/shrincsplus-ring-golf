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

## Observations

Use an indexed optional snapshot and an independent vector L. The
caller can use the ordinary vector or the focused vector with the
corresponding present-rank comparison. In Count.Ordered use

~~~lean
abbrev Table := ∀ p : P, Option (Snapshot p)
def live {p : P} (r : Snapshot p) (o : Owner p) (t : Fin 6) :=
  Finset.univ.filter (r.present o t)
def observe {p : P} (r : Option (Snapshot p)) (l : Width.Labels (width p) Alphabet)
    (s : Slot) : List Lab × Option Lab :=
  match r, Block.decode p s with
  | some a, some c =>
    let v := l c.owner c.sector c.step
    (column (live a c.owner c.sector) v,
      (a.pick c.owner c.sector).map fun i => wireLabel (v i))
  | _, _ => ([],none)
def lookup (R : Table) (L : Vectors) (s : Slot) : List Lab × Option Lab :=
  if h : ∃ p : P, s.p = widen (packed p) then observe (R h.choose) (L h.choose) s
  else ([],none)
~~~

For s at p rewrite lookup to observe using position_inj on the
chosen position. At R p = some r and decode = some c, every present
i gives membership of its mapped label by mem_sort and mem_map.
When r.Covered holds, pickExists supplies a present i, so the
chosen label is some member. For two successful observations with
equal live sets and picks and equal vector values on live ranks,
compare a decoded list by columnEq. Use pickExists on the left
to compare the two picked labels at the same present rank.
Undecoded slots give reflexivity.

If c.labels s = (lookup R L s).1 for every s and R p = some r,
then Extracts c p (L p) by columnRanks. Rewrite lookup at p and
split on decode. Use the empty case or the decoded owner, sector,
step and live set respectively. These statements need no trace.
