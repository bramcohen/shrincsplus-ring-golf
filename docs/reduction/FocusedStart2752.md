# Initial frames and empty banks for the isolated traversal

Use ReaderNormalizedStart2752 §1 and ReaderFocusedExtension2752
at 5073babdc, with the Cap files at b60865b9f7. Strengthen the
existential for isolatedStart to retain two more conjuncts
at the same b, writing d for height p.

    LogCap.OwnerStart.Installation d b
    Signer.OwnerMenu.Choices b

These are facts about the constructed reset. Arbitrary states
satisfying just the published conclusion of isolatedStart need
not have the second property.

## Retain installation and the choice bank

Keep the synthetic S and u before quietClear. The zero memory
in the construction includes every word starting in the interval
[0x800000,0x806a50). The high copy starts at 0xff6000. The
count copy, metadata and individually written words are below
0x800000. At j : Fin 21 and k : Fin 54, OwnerFinish.bank j k
has address 0x800000 + 24*(54*j.val+k.val). Its last limb
starts at most at 0x800000 + 24*1133 + 16 = 0x806a48.
No sum wraps. All three words in Reveal.lowerValue at u
are zero, and OwnerCodec.bytes concatenates three zero words.
Thus u satisfies Choices since 0 < 2^121 * 131.

In the body of SignLogA5Seek2752.seekHeaders call quietClear
as written. Write v for its endpoint. Preserve its AtSelect
witness start. For x at least 0x800000 the frame of start
applies by unfolding OutsideMenu, so ChoiceKeep.Above u v.
Replace the dispatch call by

    obtain ⟨b,run,out,inst,high⟩ :=
      ChoiceKeep.dispatchAbove start.pc start.stack start.depth

from SignLogCapChildChoiceDispatch2752. The first three results
have the types already used for Counters.dispatchFacts,
dispatchPad, search_start, installed and extraInstalled with
the same run length d.total+390. Retain inst. Compose the
two Above relations and apply Choices.above from
SignLogCapChildChoiceLaunch2752. This proves Choices b.
This step matters since Beyond alone permits omitting the first
512 bytes of the choice bank. Do not infer their contents by
an application of Beyond.

As in the original construction, choose once at constant zero
hash for each fixed p and carry, before any draw. No charge
for running this initializer is added to the suffix starting
at b. The two new facts have no free hash argument.

## Instantiate the lists

Conditional pass for ReaderFocusedExtension2752 §§1–4.
For region extensionality use the same coupled slot table on
both sides. The supplied freshness implication transfers at
each demand by in_region, so coupled_eq at both arguments
gives equality even if evalPhys returns none. Extending the
answer on the image of the atom embedding is well defined by
injectivity. Its restriction to numbered ports agrees with
the original draw by [FocusedOrders](FocusedOrders2752.md).
The left and right embeddings land in these ports. Only these
agreements transfer to the two physical lists.

For the premises at b, OfferAt supplies the position with
coefficients 1, 512, 524288 and 268435456. The largest selector
byte is at 0xffb400 + 2*615 + 1 and its aligned word and the
smallest one both lie in the high copy. Apply PairOrder.initialCoord
at the fixed input. The largest of the six lane addresses is
0x44000 + 64*255 + 48 = 0x47ff0. All six loads at each site
therefore vanish by the zero bank. Both components of fields
are zero since every packet word in the zero payload vanishes.
Thus focused_rows applies at b.

For any focused g with the given port reads, retain the
auxiliary answer y and RowModel at b. Transfer Good and no
overflow by the two side equations as in that note. Use
FixedTree.leftSide and rightSide at y with the map-id reductions
of OwnerEntry.ofFixed. Apply RowModel.ofRoot and physical_lists
as in [FocusedClear](FocusedClear2752.md) to get Successful
and StoppedLists for these same physical lists. No probability
statement about y is needed.

## Zero counters and planted banks

Use the namespace and opens of SignLogCapChildInstalledStart2752
and SignLogCapChildOwnerInitial2752. Take the following
projection of startRunning, with lists and v now fixed.

~~~lean
theorem isolated_running {d : Height} {S b : MachineState}
    {g : Hash} {lists : Nat → List RowLabel} {v : Nat → Nat → RowLabel}
    (a : Alias29.U2752.SignerLog.Scan.TargetStages.SearchStart d S b)
    (inst : Alias29.U2752.LogCap.OwnerStart.Installation d b)
    (ok : Successful d g b (b.getMem 4320) lists v)
    (choices : Signer.OwnerMenu.Choices b)
    (l : OwnerOffer.Tree) (p : Place) :
    OwnerState d g l p lists v 0 b (initial d.value.toNat).phi := by
  obtain ⟨w,pc,stack,_,pos,tree,run⟩ := inst
  have depth := searchDepth a
  have seek := a.ready
  have init : Running d g b lists v (fun _ => True) b (fun _ => 0) :=
    ⟨tree.frames pc run, fun _ lo hi _ => tree.paused lo hi,
     tree.childReady stack pos, fun _ _ => rfl, cacheAtSeek seek depth g,
     tree.seek.root, tree.seek.pass, tree.seek.twin⟩
  have inputs : Inputs d g b lists v :=
    ⟨ok,choices,depth,seek.parameters.table,seek.parameters.digits⟩
  exact tree.initialState init inputs l p
~~~

Here tree.initialSlots uses clearBanks and firstRootLimit on
frames 2 and 3. Both counts are zero. Thus the empty ordered
chains, their terminal slots and separation hold simultaneously.
This avoids inferring any order from a directory giving only
occupancy. Zero here refers to child counts. FreshCounters
still gives 1150000 callback slots and pad zero.

For the control projection use ready.emptyCursor at frame 1
and the two final rewrites of initialPoint for STEP and cursor.
Retain seek.pc, node, root, pass, ctrl and twin from tree.seek,
stack and link from a.ready, the target, OfferAt and HasCounts
from the reset. Use offerSeek and offerLink at d. This supplies
the initial control facts used by the reduced insertion argument
without constructing FieldsAt or Context. At later boundaries
these facts and OwnerState must still be advanced together.
