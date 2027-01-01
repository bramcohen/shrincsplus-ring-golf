# Original HT3 subtrees at the physical return

Stable projection for SignLogPhysicalBoot2752 at 8f20ef5ce5. Work in
Alias29.U2752.Signer.Scan.HT3.Opening with SignHT3SavedSource's opens
and SignerLog.HT3Walk. The intermediate property at the actual t
is weaker than an abstract scan correspondence.

```lean
def OccupiedValues (t : MachineState) : Prop :=
  ∀ j : ℕ, 2 ≤ j → j < 824 → ∀ p, InList t j p →
    (TopTokens.child (t.getMem p) (t.getMem (p+8))).toNat < 131 * 2^120 ∧
    (412 ≤ j → (extractWord32 (t.getMem (p+16)) 0).toNat < 5)

def SelectedCells (t : MachineState) : Prop :=
  ∀ i : ℕ, 2 ≤ i → i < 824 →
    (∃ x, SourceLabel t i x) ∧
    (412 ≤ i → (extractWord32 (t.getMem (SaveTop.source t i + 16)) 0).toNat < 5)

theorem cells_of_lists {t : MachineState} (lists : Lists t) (records : Records t)
    (left : InList t 2 (t.getReg .x17)) (right : InList t 3 (t.getReg .x18))
    (values : OccupiedValues t) : SelectedCells t

theorem roots_of_cells {t : MachineState} (cells : SelectedCells t) : ∃ c, Roots t c
```

The creation induction of [Linked producer](SignLogLinkedProducer2752.md)
specializes to OccupiedValues. More explicitly, at the empty heap no
InList proof exists. At frame j with old length c, after inserting,
split a membership at offset 32i into i<c and i=c. Earlier records
keep their first 24 bytes, even on a twin update at +28. At i=c the
first two words are the projection of the answer at width 120, hence
their zero-based integer is below 131·2^120. For j≥412 the third word
has the nonce c in its low half. Every actual tip generation takes
c<5. In the completion pass only the remaining indices through 4 are
generated. Extra internal batch records have j<412. Reuse appends
nothing. The filter and the final root scan write the output vector
and control fields disjoint from the occupied records. The first two
words and the nonce survive the ordinary return. Disjointness here is
the 32-byte slot and 72·cap footprint calculation of
[Heap return](SignLogHT3HeapReturn2752.md), including the second half
of the records on completion. No initialization of unused slots or
freshness of values is needed.

For cells_of_lists fix i and take source_mem records left right i lo hi.
Its source proof gives the range and alignment at the selected pointer.
Specialize values to exactly that membership. Choose the actual
TopTokens.child as the label, so the read equation is reflexive.

For roots_of_cells prove ∃ v, Original t i v for all 2≤i<824 by induction
on 824−i. At a tip use .low x n with the observed low 32 bits as n.
At an internal node use .up x l r on the two recursive witnesses.
Both child indices are below 824 and strictly greater than i. No
separate address equations are needed in the constructor since
SaveTop.source already follows the two halves of word three. Taking
i=2 and 3 gives c. This c uses the actual pointers at t, before the
copy. The comparison of two Returned witnesses in SignLogPhysicalBoot
can subsequently transport it without comparing old addresses.
