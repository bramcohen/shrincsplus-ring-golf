# One selected-tree copy proof for two images

| ID | Scope | Stage | Owner | Risk | Evidence | μG | Δ B | Δ CPU s |
|---|---|---|---|---|---|---:|---:|---:|
| W22.BC | 7.10.1.7 after 7.10.1.12 | 2 estimate, 3 argument | astra-w22 | med | SignSaveTop and SignLogBootCopy comparison below | 0 | −4000 | 0 |

## Interface

In Alias29.U2752.Signer.SaveTop keep the existing code lists, states,
Visit, Selected, Cursor and Done. Parameterize execution by the following
proposition. The public theorem type in this namespace is

```lean
structure CopySites (im : Image) : Prop where
  seedAt : CodeAt im 0x1018 seedCode
  readAt : CodeAt im 0x1028 readCode
  moveAt : CodeAt im 0x1034 moveCode
  linkAt : CodeAt im 0x1054 linkCode
  nextAt : CodeAt im 0x1070 nextCode

theorem runAt {im : Image} (c : CopySites im)
    {s : MachineState} {src : Nat → Word}
    (pc : s.pc = 0x1018) (tree : Selected s src) :
    ∃ t, Steps im s 14382 14382 t ∧ Done s t src
```

This is a paper signature. Generalize visit to visitAt in the same
way, adding the implicit image and explicit sites before the original
binders and changing only the image argument to Steps. Keep both
original public signatures as specializations, including visit_log.
Using the old image's Steps directly at the other image would require
a missing transport theorem. The two images may differ off these sites.

## Proof

Generalize pointers_run, transfer_run, links_run, advance_run and
begin_copy over im and c. In their symRun_sound applications supply
respectively c.readAt, c.moveAt, c.linkAt, c.nextAt and c.seedAt.
The symbolic state transformations and preconditions do not mention
the image. Keep the original transfer_ok, links_ok, word lemmas,
frame and memory proofs. The component step counts are 3, 8, 7, 3
and 4 respectively. In visitAt compose pointers, transfer, the
links step exactly when i < 412, and advance. Each composition
is at the same im. This gives cost i in both counters and all fields
of Visit, including preservation outside the slot and the two
conditional child addresses. Neither branch adds any image equality.

For n ≤ 822 maintain Cursor s t src (n+2) and both step counters
equal to 4 + 14*n + 7*min n 410. The seed yields the cursor at 2,
with the two initial records pending. For a successor put i = n+2.
Then 2 ≤ i < 824 and i < 2*i. The cursor supplies the program
counter, base and index and its pending field at i gives the source
pointer. Apply visitAt using tree.valid at i. The existing step_cursor
uses just the selected tree, bounds, cursor and visit. It advances
the saved prefix and pending interval without inspecting im. The
minimum increases by one exactly for n < 410, equivalent to i < 412.
Thus both counters advance by cost i. At n = 822 the cursor is at
824, so its pc is 0x107c and its saved field covers [2,824).
Its preserved registers give the x2 equality, with all remaining
Done fields read directly from the cursor. The common count is
4 + 14·822 + 7·410 = 14382.

At the original image pass seed_at, read_at, move_at, link_at,
next_at in that order. At the log image pass the five corresponding
_at_log declarations. Both groups already have independent proofs
from CodeAt.sub on the 25-instruction window with offset and length
pairs (0,4), (4,3), (7,8), (15,7), (22,3). Keep both placements
and their checks. Have the old modules define the generic theorems
and the later modules apply them. This adds no reverse dependency.
Keep the exact submission image, source map, Done and run counters.

## Accounting

In the frozen four-root manifest the generic hosts are SignSaveTopCode
28a81daf4, SignSaveTopStep fb0febf11 and SignSaveTop 9275d1a45
(blob prefixes). In SignLogBootCopyStep2752 86a657e82 count from
`private theorem slot_child` up to but excluding the last
`end Alias` line. In SignLogBootCopy2752 24b55af62 start at
`private structure` and use the same end rule. Neither file nor
either original execution file occurs in the 58 bypasses.

The two spans cost 9893 and 6633 B. Remove block comments by
`/-.*?-/` with dot matching LF, replace ASCII words matching
`[A-Za-z][A-Za-z0-9_']{3,}` by xx, then erase whitespace and
count UTF-8 bytes. This discounts names, punctuation spacing,
indentation and docs, leaving 4552 and 2926 B. No outer header
credit. Reserve 3478 B of 7478 for sites, generalized binders,
wrapper statements, new axiom diagnostics and call adjustments.
Reprice after implementation and do not combine with any cut that
removes either span. The separate HT3Walk event projection has
different targets. No launch disappears and the time saving from
checking fewer duplicated proofs is unknown. Validate both sets
of callers, placement proofs, axiom reports and kernel replay.
