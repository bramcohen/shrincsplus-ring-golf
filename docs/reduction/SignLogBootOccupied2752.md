# Occupied slots at the physical return

A pointer of form START + 32i with i < 2 cap does not suffice. For
example at START 0xc0000, cap 5 and END = START + 32, i = 1 fits the
allocation but points to the first unused slot. Done.out alone loses
this distinction. Also WalkWrites.put hides the stored children, and
History.turn admits arbitrary code. Retain the following facts at their
construction sites.

## Output index bound

For `tr : HT3.Loop.History im b g p m n u xs t ys cc`, prove

    g.r ≤ n →
    (∀ x ∈ xs, ∃ i < n, x.1 = g.a + 32*i) →
    ∀ y ∈ ys, ∃ i < n + cc.blocks, y.1 = g.a + 32*i

Finish is identity. The only extending ordinary turn, reuse, appends
a pointer of index strictly below g.r. On insert the refreshed prefix
has the original addresses, and the appended address has index n.
Increment n, pay one block, and apply induction. Apply to the empty
batch input with n = g.r and use endEq for the actual new END. Filtering
takes a sublist of addresses, so all surviving output words refer to
occupied slots. For a tip the tipItems enumeration is already bounded
by n. At either handler install the output assertion

    ∀ i, OUT + 4*i < USED →
      InList s j (TopBatch.w (TopBatch.read s (OUT + 4*i)))

where OUT and USED are the reads at node j + 48 and + 52.
At launch USED = OUT. The above assertion persists as existing lists
grow. No short handler occurs on the live walk.

## Preserve the first three words

Carry Lists, Records and OccupiedValues at every event. Bound END by
START + 64 cap (two arrays of cap records), and keep Pool. The allocations
[start j,start j + 72 cap j) are disjoint and the records precede OUT.
A cursor save affects no protected word. At the initial seek only slot
zero at 512 exists, with the saved hash and nonce zero. For a lazy store
retain the actual Saved witness with either nonce t and zero at a tip
or two InList child words at a join. The nonce is (END - START) / 32,
less than cap = 5. The low two words are the low 64 bits and high a,
whose high byte is digit a < 131. Both child addresses fit 32 bits.
After the store, the twin scan can only touch offset 24 of an old
or new record. No offset among 0, 8, 16 agrees with 24 modulo 32
relative to START. The final header update increments END. Hence all
old links and values survive, child list membership is monotone, and
the new record has the required links and bounds.

For a full join, retain the layout's child frame equation and the
actual begin memory equality after writing COMPLETE. Retain the
ordinary turn's Next.Frame (only USED and output may change), which
is stronger than Loop.Keep on the record region. Induct over batch
history with the same record assertion and the two input output
arrays fixed. A matched insertion uses the two loaded child pointers
at row i and column j within the respective USED extents. These are
occupied by the output assertion. Appended.prior supplies Inserted
and the final pointer write. Inserted.scan supplies Fresh and the
same twin exit as a lazy insertion. Apply the three-word argument
above. The output write, ordinary turns and final filter preserve
all payloads and child arrays. The final handler installs its output
assertion by the index bound. All other nodes use the unchanged
frame and disjoint allocations.

## Selection

On an early offer the two InList facts come directly from RootOffer.
On a late hit use Accepted.x17 and x18, the First index bounds, and
the output assertion at 2 and 3. Transport across the unchanged
return memory, then apply cells_of_lists. This argument concerns
only the actual successful return, independent of the number of
equal labels or the ordering of surviving pairs.
