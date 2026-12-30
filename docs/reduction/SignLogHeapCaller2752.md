# Lower search caller and return invariant

Addendum to SignLogHeapBounded2752 §§3–6 and ChildSlotUse2752,
against `bramcohen/opus-c1-traversal` at `3015b148f`. Proposed statements and
preservation proofs on paper. Use the Logical namespace and opens
of StartSeek, RootOffer and OfferSync, plus LowerCall, Offers and
the route names in SignMenuRouteFrame. Qualify the logical Inputs
and the unrelated dispatch predicate Attached.Inputs separately.

## 1. State that crosses each boundary

```lean
structure SearchFrame (s t : MachineState) : Prop extends Transfer s t where
  tree : t.getMem 0xb2008 = s.getMem 0xb2008
  padWord : t.getMem 0x18f8 = s.getMem 0x18f8

structure DispatchAt (p : Place) (l : Layer) (s : MachineState) : Prop where
  bound : row p l < Lower.limit (lower l)
  rowWord : s.getMem (Lower.rowSlot (lower l)) = HT3.word (row p l)
  dst : s.getMem 0x1908 = HT3.dst (cursor p l)
  room : cursor p l + Lower.depth (lower l) (row p l) ≤ 32
  table : Lower.Table (lower l) s
  leaf : l = .ht2 → (s.getMem 0x1100).toNat < 412

structure Boundary (p : Place) (l : Layer) (I : Inputs) (H : Heap)
    (s : MachineState) : Prop where
  active : H.active = 1
  seek : AtSeek l I H s
  shape : Shape l H none
  links : ChildSlots l H
  src : Source l I s
  env : Environment l s
  dispatch : DispatchAt p l s
  pos : 0 < slots s
  small : pad s < 14

def Caller (p : Place) (l : Layer) (I : Inputs)
    (s : MachineState) (b o : Nat) : Prop :=
  ∃ H, Boundary p l I H s ∧ 2 * freeSlots l H ≤ b ∧
    potential l H + 40 * slots s + 300000 ≤ o
```

Use Φ from §3 as potential. Prove
`Offers.Search h p l (Caller p l I)` for all h,p,l,I. Its paired
strengthening starts with Boundary p₁ l I H s₁, Boundary p₂ l I H s₂
and Side l s₁ s₂. Keep separate costs and caller coordinates. Share
the hash, inputs, heap and layer. Conclude both actual runs to End,
each within Offers.loop's three bounds, with equal call lists and
result tags. In the selected case retain both root hits, Same at
each offer entry, and both selected callback witnesses for the
common heap. These give the two Views for ChildSlotUse. Comparing
a specific row by SameCells additionally uses the same row on both
sides. Arbitrary places do not have equal cursor or row words.

DispatchAt moves along Preserved. The row slot, 0x1908 and 0x1100
are Safe by layer cases. For Table unfold modAt and getHalfword,
apply Preserved at the aligned tab address (tab_nat, i < 9, ROM
at or above 0xff6000). Environment consists of x2 = 0x18d0,
the **link** at 0xb2000 = resultPC l, and allCounts (Bitmap.mem s).
Transfer.env transports all three, using Preserved.counts. Transfer
already includes x2 equality, the link, **full** 0xb2010 equality
and Preserved. The extra two words are outside Safe. In particular,
AtSeek can hold after changing only 0xb2008. Such a change breaks
the next Resume.pos.

## 2. Initialization and frame induction

* From Request take row_bound, Saved.row_index, cursor, room,
  Saved.table.lower and Saved.leaf as in Picked.inputs. Use
  Offers.after_builder with the counts table, lower leaf setup
  and Built to get resumePC, Environment, zero pad and Preserved.
  Move DispatchAt along it. For a standalone stage require these
  entry facts explicitly. Take source_of at resumePC. For two
  runs require the same saved tree and all nine words of each
  live triple, then use inputsOf_congr. Require agreement at
  (parent l).offset, at 4320 after shifting by (parent l).shift,
  and at 0x18f0. These are separate caller hypotheses to discharge
  from the two stage setups. No agreement of old counts is needed.
* Use startSeek, keeping Ready on that very run. Ready.state and
  Ready.mem give x2, Preserved, link, tree and pad. For Outside use
  the descriptor end ≤ 0xb1000, Safe below 0x80000 or above the
  cleared heads region, and the two explicit exclusions in Ready.mem.
  Source triples are in [0x80000,0x92000), also outside. Use
  Preserved.counts and transport DispatchAt. Ready.count writes
  the low half. Extract with extractWord32_replaceWord32_same as
  in initial_slots, obtaining slots = credit l > 0 by ceilings.
  Both pads are zero, hence Side at seek. shape_zero and empty
  lists give Shape and ChildSlots at H₀. Use Offers.supply directly
  with this setup Span. An arbitrary First witness need not supply
  everything obtained by startSeek.
* Strengthen the live induction of §1 with SearchFrame from its
  start to each prefix end. Compose pointwise. At stores prove
  disjointness for each Safe address and the four words 0xb2000,
  0xb2008, 0xb2010, 0x18f8, and carry x2 through register updates.
  Packet and hash reply writes are in [0x2000,0x2060), descriptor
  writes in [0x92040,0xb1000), list writes in [0xc0000,0xfcf000)
  by lists_low and lists_fit. For 128 four-byte heads use the
  concrete starts 0xc0000+32c and 0xc0000+104c for c = capacity l 2.
  Add at most 508 and align down to a doubleword. Check both ends
  by layer cases. A bound by 2^24 alone would overlap Safe.
  Include the failed helper via root_miss's outside-slot equality.
  Retain the existing Realizes.triples independently. These facts
  require reopening the phase witnesses, since Plain and Det alone
  forget memory equality.
* On output keep Shape l H' none at a root hit, ChildSlots for H',
  the actual Outcome and its first-stop index. Recover Trail for
  each nonveto root from the strict child slots. Apply Outcome.stop
  and extend SearchFrame by Same. Thus at Stop the tree equals
  I.tree, the full pad is unchanged, slots agree by Transfer.slots_eq
  and Environment and DispatchAt hold. Use Safe at (parent l).offset,
  4320 and 0x18f0 by layer cases. Rewrite before shifting. Together
  with padWord and low extraction from count this transports Side,
  first to the search ends, then by Side.congr to the offer entries.

## 3. The universal continuation

Take the bounded theorem with the extra frame and cost witnesses
below. Call the exact search trace qs, c = qs.length, and d the
ordinary cycle charge through Stop, including the possible jump.
Write F and F' for freeSlots at the two heaps. Choose left = b−c
and rest = o−d before seeing a callback. Prove

    c ≤ 2F,   d ≤ Φ(H) + 40 + 300000
    on hit, c + 2F' ≤ 2F and d + Φ(H') ≤ Φ(H) + 40.

Thus c+left ≤ b and d+rest ≤ o. A miss at parent.pc 55
contradicts Again.atOffer by cases l. On a hit take **any**
Again h l u v. There is no path premise on this quantifier.

1. Use again_seek with the retained RootHit, Same, Again and
   u[0xb2008] = I.tree. Its proof uses Done.snapshot, Done.base,
   Resume.pos and the zero batch. The logical heap H' already
   records the consumed link. Retain its root, Shape and ChildSlots.
   Source follows from the restored realization's triples and
   Done.frame at 0xb2008 via high_away.
2. Apply Again.env and kept to obtain Environment and DispatchAt.
   Use again_slots and again_bonus for positivity and pad < 14.
   By Done.debit and positivity at u, BitVec.toNat_sub_of_le
   gives slots v + 1 = slots u = slots s. This argument works
   without assuming that the callback came from Offers.priced.
3. Subtract the hit inequalities. The next heap has 2F' ≤ left
   and Φ(H') + 40 slots v + 300000 ≤ rest. Thus Caller holds
   for every such v. No extra search is funded at zero. A separate
   zero-entry interface may use Offers.exhausted directly at Stop.

## 4. Two callbacks with their actual traces

Induct on common natural slots. Reconstruct the two first stops
as in SignLogHeapBounded. Minimality makes the iteration indices
equal, hence the same logical trail and H'. Use Outcome.sync.
For two misses Offers.miss costs three quiet steps to resultPC
with tag zero. For two root hits use query_eq at the pre-jump
roots (strict slots and rec_words), then query_congr along Same.
Use RootHit.veto_iff and Same on registers for veto equivalence.
The count is positive so both offerCalls are the same singleton.

Strengthen Offers.priced **inside** its proof. Keep its exact k,
Prefix, TracePrefix and FixedSegment. In conclusion retain the
disjunction from decision_return, refining its right arm with
status ≠ 4 directly in the by_cases proof. The weaker exported
disjunction does not enforce this refinement. The common query
gives one answer. Apply status_eq with Side, which needs both
0x18f0 and 0x18f8. For a drawn unscreened reply pads 12 and 13
give 0 and 4 respectively, despite identical packets.

* **Correction to §6 of the bounded note.** On this image an
  internal status 4 takes Offers.refused, a 17-step quiet return
  to resultPC with **x10 = 0** on both sides. Use the first arm
  of decision_return and the Safe proof from conclusion. Do not
  ask for Completed there or send this case to caller_four.
* Otherwise use both Completed witnesses and offer_sync. In the
  zero-return and selected branches retain End as in OfferEnd.
  For selection keep the two Children facts and reconstruct View
  with Same, Done.snapshot and Done.frame via high_away at the
  occupied words. Apply ChildSlotUse before forgetting the roots.
* For the two resumes form Again on each side as in OfferEnd,
  applying Done.debit to the common nonzero remainder. Invoke §3.
  The next Side uses kept for digit, shifted parent and target,
  Done.debit for the low count and Completed.pad for the pad.
  Unfold refusals and drawn and rewrite target, pad and answer.
  The screened test then has identical arguments. Status equality
  alone would lose the distinction between the two ways to get
  status zero. Recurse at the strictly smaller slots.

Append the exact search, offer and recursive lists in that order
using Prefix.trans and TracePrefix.trans. Compose fixed costs by
bind at the very same endpoints. Use the inequalities of Offers.loop
on each side, with length_le, 206 + bonus, k ≤ 12244, again_bonus
on resume and bonus ≤ reserve on termination (pad < 14). Project
to Span only after comparing the lists. Compose End.pre back
through the frame and use End.report with extra_safe.

## 5. Price the actual witnesses

Keep a single edge certificate with Prefix and TracePrefix at k
and qs, FixedSegment image h (fun w => w = t) s qs.length d,
and k ≤ qs.length + d. For ordinary runs keep Steps with their
actual cycles, Quiet and empty trace. Use FixedSegment.steps
and next. For each HASH retain fetch, x5, validity and x11 = 64
from the packet proof. Apply FixedSegment.hash, one block by
hashInput, and the trace rule at the same state. Include the
optional second tip HASH. Use addition under trans and bind,
then weaken. Never multiply the variable scan charge by four.

* Plain already gives unit cycles for seek, row and resume.
  Keep the one-step branch proof in RootHit.jump for its unit
  charge. Thus a saved root restart still costs at most 10+27+1.
* For tip and matched walks keep unit cycles in the repeating
  scans and bound the surcharge in the fixed part by 18.
  Static check on SignLogCode2752.code at the pin, unpacking
  each block low 32 bits first, gives the following RV64 M
  instruction addresses in the three bodies (hex).

      HT0   3b28 3b64 3b6c 3b70 3b74 3b7c
      HT1   463c 4678 4680 4684 4688 4690
      HT2   5140 517c 5184 5188 518c 5194

  For transcription split each symbolic block at the loop entry.
  Check instructionCycles on the fetched words. Each listed
  instruction occurs at most once on the straight-line body,
  with a three-cycle premium. The ordinary duplicate scan
  back edges go to 3b8c, 46a0, 51a4 respectively. The shared
  indexed helper at 3c54 also loops outside the premium sites.
  Check both the first iteration and the back edge using the
  walk induction. Thus the fixed parts 90, 55 and 59 plus 18
  all fit 160. HASH steps may stay in the upper estimates.
  For the single failed helper even 4·2616 is affordable.
  The instruction projection keeps its original 2616. The cycle
  version of the terminal surcharge fits since
  12·320 + 4·2616 + 1000 < 300000.
* For startSeek use recover on the empty trace and max_cycles.
  Budget 4·(413 + 74·length l) ordinary and zero blocks. With
  Φ(H₀) + 40·credit + 300000 this raises the three §3 totals to
  361457868, 350654942, 370749592, below Offers.work respectively
  390672864, 374970762, 390018868. The block budget follows
  from F₀ = totalRecords. This is the first Span and the two
  resource inequalities required by Offers.supply.

## 6. From resultPC to the first stage cut

For selection combine End.base, transported DispatchAt and
End.pick. Take left, right, trail and digits from that Picked
witness. These are exactly the eleven fields of Attached.Inputs.
Equivalently move Request.toSaved through Report.frame and base,
compose Report.selected's cursor equality with Request.cursor,
and apply Picked.inputs. The digit bounds are post-callback facts.

Keep a quiet certificate through the cut for each result tag.
Its invariant over a Steps derivation is that every step **source**
fails TargetStages.stop l. Induct on that derivation to obtain
Prefix and TracePrefix [] of its length and use the original Steps
for fixed cost. No condition is imposed on the final state.

* For zero retain all four ordinary steps in Row.stopped_zero.
  Check caller offsets 0,4,12,16, ending at the layer missPC.
  For an abstract End with x10 = 4 use caller_four at offsets
  0,4,8 ending at 0x136c. Check these finite exclusions by cases l.
* For one retain the three selected steps at offsets 0,4,12.
  Strengthen Lower.to_reveal_framed with the source-PC condition
  through start, iterate_framed and loaded.finish. Keep sources
  in the three lower body windows and the shared divider window
  of PathWindow.windows, including the saved divider return into
  the body. Check each symbolic block's offsets, concatenate in
  the iteration induction, and let the final step reach exitPC.
  All four half-open windows exclude all three cuts by layer
  cases. Preserve the source condition under PathWindow.transport
  by the same step induction. Inside alone also admits revealWindows,
  including exitPC itself, so it does not justify the condition.
  Retain the Output and original bounds of after_dispatch_framed.
  When only queryTrace is required, through_result already suffices.

These suffixes consume no query blocks. Charge their ordinary
cycles separately from Offers.supply. For a full fuel comparison
use the existing one-million margin from ceilings for dispatch
(depth bounded by room gives at most 684·32 + 682 steps). Include
any earlier builder prefix in its own budget. Only now apply
end_unique to complete runs from the same start under the same
hash. Between distinct starts use the paired induction of §4.
