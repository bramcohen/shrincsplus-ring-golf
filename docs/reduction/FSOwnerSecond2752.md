# No second-list charge on an unflawed owner tape

This supplies the zero term in [Owner count §4](FSOwnerCount2752.md#4-fresh-success-moment)
for the extended strict budget. The statement is pointwise, including
prefixes stopped by fuel, acceptance, refusal or veto. There is no
uniformity or independent-replies premise in the counting argument.

## Interface to the budget

Use OwnerRun as in [§5](FSOwnerCount2752.md#5-proposed-lean-interface)
and Expanded and flawed from [Calls.Degrees](../../src/Uniform2754CallsDegrees.lean).
Below is a proposed signature. FirstPass is the local trace relation
specified below. Its trace argument can be hidden by existential
quantification. The conclusion is the premise to pass to the budget.

```lean
open Uniform2754.Calls ShrincsGolfCandidate.Match
variable {N V : Type} [Fintype N] [DecidableEq N]
  [Fintype V] [DecidableEq V] {w : Width}
  (π : V → N) (res : ∀ b, N → Fin (2^b))
  (run : Expanded N V w → OwnerRun w)

theorem second_on_good
    (rep : ∀ p, FirstPass π res p (run p)) :
    ∀ p, ¬ flawed π res p → (run p).second = 0
```

Equivalently for a sample space Ω take tape : Ω → Expanded N V w,
run : Ω → OwnerRun w and rep : ∀ a, FirstPass π res (tape a) (run a).
Then for each a with ¬ flawed π res (tape a) one has
(run a).work = (run a).v.work by adding zero. Any bound for the latter
by needed π res acc (tape a).1 transfers without increasing it.
This lemma requires no hypothesis about acc. It does not itself
establish the needed bound or the tape coupling.

## Minimal mathematical interface

An implementation can factor rep through the following smaller
obstruction. Define Blocked π res S o t recursively in the shape
S, with o : Orc N V S and t the number of already delivered entries
at this node, or already issued offers at the root.

* At a tip with cap n the proposition is n ≤ t.
* At S = join b n l r write X = vls π res l o.1 and
  Y = vls π res r o.2. Put D(s) = disc (eqr (res b)) X Y s.
  The proposition is

      n ≤ t ∨ ∃ s, (D(s)).length ≤ t ∧
        (if s % 2 = 0 then Blocked π res l o.1.1 (s/2)
         else Blocked π res r o.2.1 (s/2)).

This definition can include the two internal menu levels of each
owner. The actual full test at a menu frame always uses the first
disjunct. In particular it need not identify a machine frame for
a quarter or a half. Let TwinCaps S mean that at each join the two
child caps agree, recursively, and make it true at tips.

The exact sufficient hypotheses for the final implication are

```lean
(g : Goodn π res (shape w) p.1.1)
(sym : TwinCaps (shape w))
(obstruction : 0 < t.second →
  ∃ j, j < (shape w).cap ∧ Blocked π res (shape w) p.1.1 j)
```

Here t : OwnerRun w. The first follows from ¬ flawed by excluding
its first disjunct. The second follows by unfolding
[shape](../../src/Uniform2754CallsSearch.lean) at the three widths,
or recursively from [fits_shape](../../src/Uniform2754CallsScan.lean).
The third is a fact about reaching a full frame, proved below from rep.
These hypotheses use no bound on t.second besides its natural type.

**Lemma.** Given Goodn π res S o and TwinCaps S, Blocked π res S o t
implies S.cap ≤ t. Induct on S, generalizing o and t. At a tip or in
the first disjunct this is immediate. In the other case take the
indicated child. Goodn supplies both child hypotheses. By induction
its cap C is at most s/2, so 2C ≤ s. By
[Goodn.len](../../src/Alias29PortAll.lean) and length_map,
X.length = Y.length = C. The last conjunct of Goodn gives
n ≤ (D(2C)).length. The [disc recurrence](../../src/Alias29PortDisc.lean)
appends newp at each step, hence its length is monotone even after
the lists end. Consequently n ≤ (D(s)).length ≤ t. This proves the
lemma. At the root it contradicts j < (shape w).cap in obstruction.
Excluding positive second proves second = 0.

## Local signer hypotheses and proof of obstruction

FirstPass π res p t refers to the actual owner episode represented
by t, from initialized owner frames to the first entry into completion
or the end of the episode, whichever comes first. Use the following
local facts. They describe only visited records and control transfers.
No hypothesis says that all lists fill or that the search succeeds.

1. The image, entry, disjoint storage and preservation invariants of
   [Signer visit](Uniform2754WorkerThreeSignerVisit.md) hold.
   Frames use the heap, strides and caps of
   [owner_tree](../../generators/owner_image_2752.py).
   The initial root has STEP=CUR=0, phase zero and 722181 credits.
   A nonroot frame starts empty. No other parent advances a child.
2. On the tape in question, a newly read owner tip agrees in order
   with the corresponding private subtree's vls. For every newly
   appended nonroot match the projected reply agrees with the
   corresponding input of the tape's child function. The label test
   on these values agrees with eqr (res b) at the parent. This is the
   **reply identification** part of the representation, restricted to
   queries reached before completion. For the concrete wires use
   [owner_inputs and owner_values](../../src/Uniform2754CallsDirect.lean)
   and the increasing menu prefix of [Owner count §2](FSOwnerCount2752.md#2-work-on-the-two-lists).
   It suffices to require this identification on unflawed tapes.
   The extra two collision exclusions can be used by that supplier.
3. The phase-zero cursor transitions and callback restoration are those
   of [_read, _pair, _batch and _offer](../../generators/ht3_image_2752.py).
   A callback either stops the episode or returns to this cursor with
   the debited count and unchanged owner lists. In particular the
   callback is present. See [Offer.loop](../../src/SignOwnerOfferLoop.lean)
   and [Selection §§4–5](Uniform2754WorkerThreeSelection.md#41-an-interrupted-search).
4. The recorded second counts only second-list misses, with a pending
   one chargeable only after entering that path. In particular a
   positive second witnesses an actual entrance to the second-list
   code in this same episode. A global cap assigned as padding would
   not have this property.

[PairStore](../../src/SignLogPairStore2752.lean) checks the machine
part of item 2 at all three owner sites and the three lower sites of the
capped signer. A matched root jumps to offer in one instruction. With
the pair and table invariants, a nonroot executes 13 preparation steps,
one HASH and 29 steps to parse the answer, store the pair and call the
helper at `0x3c54`. This costs 60 ordinary cycles and one block. The
helper receives both child links in the saved record, the full packet,
the answer, the saved tree word and the label in x16. Offset 42 in the
matched block now calls the helper with x1 pointing at offset 43.

* Below depth one, the helper loads START and returns to the first twin
  test at offset 43 in four more steps, for 64 ordinary cycles in total.
  Memory is unchanged. The returned state agrees with the cursor view
  except for x1 (the return address) and x9 (the parent).
* At depth one, the helper bypasses that test. Given the bucket chain
  at helper entry, it takes at most 2567 more ordinary cycles. Acceptance
  writes the link and resumes at offset 54, with at most
  `10 * chain length + 10` extra cycles. A duplicate or a full chain
  leaves memory unchanged and takes the miss path at offset 199.

Identifying the packet with the abstract child function, supplying the
bucket chain and following the deeper twin scan remain separate.

Here is the extraction from these local facts. In phase zero a root
match goes to offer, including when a twin has been marked. In the
callback version the twin check on acceptance leads to miss, never
to batch. A callback return of four stops. On refusal the zero-credit
check also leads to miss. Thus re-entry to seek after an offer implies
strictly positive remaining credit. Since every offer decrements the
same initially positive counter, a root seeking a child has issued
j < 722181 offers. This equals the strict inequality j < (shape w).cap
by [the three shapes](../../src/Uniform2754Search.lean).

The only entrance to completion in this version from phase zero is
through full. Before the phase changes, batch_draw is inaccessible
and the root skips the END test. Thus a positive second requires a
first full at a nonroot seek with END ≥ LIMIT. There have been
at least cap completed entries there, since END starts at START and
advances by one 32-byte entry and LIMIT is START + 32·cap. This is
the base disjunct of Blocked.

[Twins.scan](../../src/SignLogTwinScan2752.lean) verifies the END
advance for a matched pair on the capped log image, given the live
layout at the first twin test. At all six sites the cap changes
the instruction at word offset 42 in the matched block. The proof
checks offsets 43–59, which cover the scan and all three exits.
The scan checks up to n previous entries in at most 7n + 2 ordinary
steps. A hit flags the first equal entry and the new one. A miss
leaves the flags and x26 alone.
The END store preserves START and advances END by 32 in both cases.
Including that store, the exit takes 3 more steps in mode zero, 5 in
mode one and 6 otherwise. Establishing the layout and relating the
selected records to the owner tape are separate obligations.

Follow the outstanding requests back up to the root. At a parent
waiting for the child, write STEP = 2i+e with e=0 or 1. CUR was
zero when the request was made. Exactly i+e left and i right
entries have already returned, hence the supplying child has i.
To justify the count and the required inequality for D, start at
STEP zero. Each successful read at the even step scans the new
left item against the first i right items. At the odd step the
new right item meets the first i+1 left items. This is precisely
newp in its two cases. Use the tip and reply identifications in
item 2 inductively up the tree, so the returned lists are prefixes
of X and Y. The ordered match pointers correspond to the ordered
pair in newp. A match saves the **next** partner in CUR. Resuming
that half-step does not ask for another child, even if CUR points
to the end. Only exhausting the partners advances STEP and clears
CUR. Every match on a completed step has therefore already been
appended or offered, once, before the new request. By induction on
completed steps the delivered count t at that request satisfies
(D(STEP)).length ≤ t. A blocked descent freezes the parent's STEP
and count until return. This yields the second disjunct of Blocked
at each ancestor, ending at the root with its strict bound j.
An interruption before completion cannot have a positive second.

[Partner.search](../../src/SignLogPartner2752.lean) verifies the
partner test on all three lower seek loops of the capped log image.
The [seek window](../../src/SignLogHeapSeek2752.lean) includes the
call at offset 38. The count starts at offset 39, after that call.
For a bounded row of n remaining partners it takes 4n+5 cycles on exhaustion
and 4i+9 for the first equal label at zero-based offset i. It records
the ordered pointers on a match. `Partner.Exit.position` reads back
the actual STEP and CUR fields. A last-slot match costs the same as
exhaustion, but saves the end pointer with STEP unchanged. Exhaustion
clears CUR and writes the incremented count. The caller still has to
identify the machine row with the corresponding list prefix and
justify the subsequent resumption.

The argument is conditional on the trace representation. For example
the abstract OwnerRun fields alone permit second = 1 with physical = 0
and a valid visit, even at an unflawed p. The new obligation for a
signer supplier is the local correspondence above, or just obstruction
on the unflawed tapes. No second-pass cost can be discarded on arbitrary
tapes merely from the physical call upper bound.
