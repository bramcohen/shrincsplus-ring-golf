# H4 and H5. Child lengths at a lower heap row

This argument concerns the lazy lower search of
[Traverse at 9be39ddd1e](https://github.com/bramcohen/shrincsplus-ring-golf/blob/9be39ddd1e/src/SignLogHeapTraverse2752.lean)
and its imports. It uses `Regs.batch` (x7 = 0). It makes no assertion
about a separate batch traversal.

## The exception between insertion and pop

A saved cursor means a draw is present. A zero cursor can describe
an untouched subtree, a frame between rows, a parent waiting for a
child, or that same parent immediately after the child inserted.
Thus membership of the active path cannot characterize zero cursors.
For example, after the first descent the unvisited sibling still has
zero cursor. Also, `tipped`, `matched` and `appended` change the
active record list without writing the parent. At word 18 the
parent already has its draw in the child list, with parent CUR zero.

Use a parameter r of type Option Nat. Take r = some n at
`.resume n` and none at seek, tip, row and matched. Put A = H.active,
N = count l, m(j) = (H.frame j).recs.length and C(j) = capacity l j.
Use the existing frame indices 1 through N−1. Define Shape(l,H,r)
by the following clauses.

* 1 ≤ A < N, m(1) = 0 and m(j) ≤ C(j) for 2 ≤ j < N.
* Form the path from A by successive divisions by two, stopping at 1.
  For each adjacent child u and parent a on this path, require
  u = 2a + step(a)%2 and cur(a) = 0. If a ≠ 1 require m(a) < C(a).
  No restriction of this kind is imposed on A itself.
* If r = some n require A ≥ 2 and m(A) = n+1.
* For **every** internal a (1 ≤ a < N/2), write

      step(a) = 2i + b,    b ∈ {0,1}
      d = 2a+b,            p = 2a+(1−b)
      pending(a) = (r.isSome and a = A/2)
      made(a) = (cur(a) ≠ 0 or pending(a)).

  Require

      m(d) = i + 1[made(a)]
      m(p) = i + b
      cur(a) ≠ 0  →  ∃ c, 1 ≤ c ≤ i+b and
          cur(a) = (recAddr l p c).truncate 32.

  The lower bound one is for a **saved** cursor after a hit. Zero
  is the fresh starting index at word 24 after a pop. The path
  clause makes the two alternatives for made mutually exclusive.

One heap predicate `RowShape l H` is ∃ r, Shape(l,H,r). When A ≥ 2,
look at its parent. That parent's drawn child is A, so m(A) is its
half-step rounded down, plus one exactly in the pending case.
Consequently the heap determines r, including its index. A = 1
forces none. Require the witness to agree with the phase. Stopped
can use the existential alone if the terminal rule retains the heap.

## Row consequence

For cur(a) nonzero the draw at index i exists and the partner
has exactly i+b records. Since adjacent children have equal capacities,
i+1 ≤ C(d) = C(2a). Hence step(a) ≤ 2 C(2a)−1, sufficient for
`remaining_advance`. Sibling equality follows by splitting
`LogHeap.schedule` by layer. Every threshold is even, including
248, 496 and 992. The same argument applies to a pending draw.
Even with no draw, the two lengths give step(a) ≤ 2 C(2a).
At equality a descent to a full child may end at Miss. There is
no permission to read record C(2a).

`rec_toNat`, `lists_fit` and `lists_low` in RuleMatch give
0xc0000 ≤ lists + 32c ≤ 0xfcf000 for c ≤ capacity, including the
one-past address. Truncation to 32 bits and zero extension therefore
recover that pointer and it cannot be zero. The step fits by the
same capacity schedule (maximum 11800). This justifies the logical
interpretation of the two words at offsets 24 and 28.

## Preservation

Start at the empty root with r = none. All cursors, steps and lengths
are zero. For a later restart at the root use the shape left by the
root row, retaining its saved cursor. A restart that edits frames
separately needs its own preservation proof.

1. **Seek and descent.** Dispatch alone does not change Shape.
   For descent use `seekCase l H = .descend` and r = none. A is
   internal, CUR is zero and either A = 1 or m(A) < C(A).
   `H.descend` extends the path by exactly d. The new edge meets
   all path conditions. No frame changed and pending is false
   everywhere. A saved row inside d is allowed.
2. **Insertion.** Start with r = none, A ≥ 2 and m(A) < C(A).
   These follow from tip dispatch or `MatchAt` with the phase
   condition. In each of `tipFrame`, `matchedFrame` and
   `appendedFrame`, the optional List.set preserves length, the
   singleton append adds one and step and cur stay fixed. No other
   frame changes. Take n = old m(A) and r' = some n. At a = A/2
   the path condition gives d = A and cur(a) = 0. Before insertion
   m(A) = i, hence n = i. Exactly this parent changes made from
   false to true and exactly its drawn length increases. No other
   internal node has A as a child. The path and strict ancestor
   room still hold, even when A itself just filled. This proves
   all three insertions, including a twin flag or chain-link edit.
   A duplicate or bucket overflow going directly to Miss leaves
   the heap alone.
3. **Two entries to the row.** For H4 take a = A, r = none and
   use the saved c. For H5 take a = A/2 with r = some n. By shape,
   d = A and n = i. `TopSeek.Shared.resume` pops x4 to a, uses
   the old child as drawn and its sibling as partner, and starts
   x16 at recAddr l p 0. Use c = 0. The sibling identity follows
   from addr j = 0x92000 + 64j and toggling bit 6. At this point
   the parent CUR in memory is still zero. Treat the pop and row
   as one transition, or use a transient row predicate with
   m(d) = i+1, m(p) = i+b and 0 ≤ c ≤ i+b. Do not assert ordinary
   seek shape at the popped parent before writing offset 24.
4. **Match.** On a hit at relative position t < i+b−c, replace
   cur(a) by the truncated address at c' = c+t+1, keep step fixed,
   set active to a and clear pending. Since 1 ≤ c' ≤ i+b this is
   a nonzero saved cursor. The same draw remains made, now witnessed
   by CUR on either entry. The path loses the last edge on H5 and
   stays unchanged on H4. All record lengths are unchanged. The
   drawn and partner indices are i and c+t, exchanged for b = 1
   to get left and right order. For a ≠ 1, room for `MatchAt`
   follows from dispatch on H4 and strict ancestor room on H5.
   The root goes to its offer rule instead.
5. **Advance.** On exhaustion set active to a, increment step(a)
   by one, clear cur(a) and pending, and preserve all record lists.
   For b = 0 the old left and right lengths (i+1,i) become the
   required undrawn odd pair. For b = 1 they are (i+1,i+1), the
   required undrawn even pair at i+1. Only a changes step and it
   is now the active node, so no retained path edge depends on
   its new choice. This covers an empty partner range and a
   one-past saved cursor. Apply `remaining_advance` at a, including
   when a is the popped parent.

Insertion decreases freeSlots, advance decreases halfSteps, and
saving a hit preserves both sums. Active changes alone leave the
sums unchanged. Thus the existing rank comparisons apply, with
resume to matched decreasing weight even after a pop.

## Required interface changes at this revision

**Guard preservation by the phase.** The current `Rules.descendInv`,
`matchInv` and `appendInv` quantify over every heap satisfying Inv.
They cannot preserve this shape unconditionally. From the empty
root their unguarded match update appends a root record. Even if
one requires A ≥ 2, two inserts at the same child without a pop
violate the parent equation. `AtResume` by itself specifies two
registers for n but never identifies n with the last occupied slot.

One implementation keeps the ledger Inv and its existing rules
unchanged and conjoins Shape(l,H,r(phase)) to `Traverse.Real`.
Thread that conjunct through `seek_step`, `match_step`, `phases`
and the initial hypothesis of `search_run`. At stopped retain
existential shape if needed for restart, otherwise drop the conjunct.
If the heap predicate must be carried literally in Inv, use
`Inv H L = LedgerInv H L ∧ RowShape l H` and also require the
phase agreement in Real. Restrict the three preservation fields to
the cases in steps 1 and 2 above, passing the dispatch equation or
MatchAt and the none witness. The invocations already have these
guards once Real is strengthened.

**Carry the live registers.** `PhaseReal .row` currently contains
Here, pc and the dispatch equation. The memory predicate and x4 do
not determine the remaining row registers. In `RuleSeek.join_case`
retain the `TopSeek.Children` equalities from `Shared.join` through
`SeekEnd.row` and `PhaseReal .row`. At word 24 require

    x4 = addr a     x9 = addr d     x8 = addr p
    x13 = w (2i+b)  x14 = w b       x16 = recAddr l p c.

For a saved row use the zero-extended CUR in the last equality.
For H5 use the separate six-step resume result above. In both
cases `TopSeek.current` is the drawn slot i. Since batch is false,
`clipped` is the limit at partner index i+b. Thus
`PathWindow.RowInput` has comparison count i+b−c. The frame
bounds give the three descriptor spans, `rec_span` gives the
drawn span, and the partner span follows by alignment and
`rec_toNat` at both endpoints. No load at one-past is required.
The resulting `RowResult` writes exactly the packed step and
cursor used in steps 4 and 5. Its memory preservation outside
that word must still be transported to Realizes using layout
separation. This note supplies the shape argument, leaving that
machine-state transport and the ledger accounting separate.
