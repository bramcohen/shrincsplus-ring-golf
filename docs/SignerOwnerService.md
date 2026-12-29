# First owner search in the 2,752-byte signer

[Search.first_pass](../src/SignOwnerSeekRoute.lean) starts at the installed
owner seek in `Signer.Scan.Attached.Route.Search`. It covers repeated
child requests, misses, matched insertions and restarts of suspended rows
up to the first root hit or the first saturated frame. The theorem takes
an arbitrary fixed HASH function and the usual retained-address condition
on the caller's memory. `Search.first_pass_salt` also carries the loaded
`SaltRecords` to the same endpoint.

## Execution from a request

The lower-level lemmas are in `Signer.Scan.Stores.Owner.Heap.Seek`.
They build on the [frame inventory](SignerOwnerInventory.md).

* [Request.service](../src/SignOwnerSeekService.lean) accepts any nonroot
  frame at seek, including a parent with a saved cursor. It returns one new
  record at word offset 18 or stops at word offset 150 on a saturated
  frame in that subtree. The returned count, END, LIMIT and STEP/CUR at
  [earlier frames](../src/SignOwnerSeekEarlier.lean) give the caller its
  parent row and the peer count after a nested service.
* [Prepared](../src/SignOwnerSeekPhase.lean) records the mode, ports,
  list inventory and menu parameters. Each inner node is waiting for a
  draw or has a saved scan cursor. On a child return only its parent
  needs to resume. The [row proof](../src/SignOwnerSeekRow.lean) restores
  that parent after exhaustion, or appends the matched pair and saves
  the first untested partner before returning to the next caller.
* [AtRoot.run](../src/SignOwnerSeekRoot.lean) alternates requests to
  frames 2 and 3. `Matched` has the root pointer, word offset 90, and
  `Lazy.Hit` with the skipped partners and ordered registers `x17` and
  `x18`. `Saturated` has the actual frame pointer, word offset 150 and
  END equal to LIMIT. Both outcomes preserve a prepared heap.
* [Path](../src/SignOwnerSeekPath.lean) composes `MenuMiss.Path` with
  owner inputs, the retained walk and every word in the control area
  `[0x100000, 0x101000)`. The loaded route also retains the path cursor,
  link and `Saved` state. No child runs or label outcomes are premises
  of the complete search.

## Compression allowance

`remaining` sums the unused slots from the actual END and LIMIT of each
frame. It allows 49 blocks per leaf slot and one per inner slot. The
[debit proof](../src/SignOwnerSeekFunds.lean) charges exactly one slot on
an append and leaves the allowance intact on a scan or descent. The
actual menu allowance can be smaller when one or both halves are cached.
The [installation proof](../src/SignOwnerSeekBudget.lean) reads the row
sizes and shows that the path allowance plus `remaining` at exit is at
most the following total.

| Height | Inner slots | Leaf slots | Block allowance |
|---:|---:|---:|---:|
| 4 | 38,074 | 9,856 | 521,018 |
| 5 | 40,666 | 8,768 | 470,298 |
| 6 | 43,130 | 13,504 | 704,826 |

Termination uses these finite slots, the increasing frame index on
child descent and a single saved-cursor restart before a fresh draw.
The ordinary cycle count remains existential in `MenuMiss.Path`.
The search stops before the root callback or full handler. It does
not determine which frame fills first or how the handler proceeds.
