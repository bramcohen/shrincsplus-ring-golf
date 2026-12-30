# Bounded marks from boot through paid retries

Paper interface for A5 at astra-w19-a5-permit 9aea5f080 and the
indexed driver and heaps at opus-c1-traversal 3015b148f. The two
pins supply different modules. This is a design for their union.

**The persistent fact is TopBank at the current physical state.**
Each paid attempt builds a fresh HT2 bank, then HT1, then HT0.
Require a lower bank only after its producer and maintain it until
its consumer. No initial condition on the three scratch banks is
needed. A failed attempt can leave any of them stale. This also
avoids proving a false preservation claim for a new selected leaf
overwriting last attempt's buffer.

## 1. Interface for the producers

Use the existing A5.TopBank from SignLogA5Bank2752. Move its
definition to a low dependency file importing the record reader
and OwnerCodec.bytes before importing History. Keep the qualified
name. Alternatively keep the proofs in a downstream file and
parameterize the indexed induction by its extra state predicate.
Do not import A5History back into its own indexed dependencies.

```lean
def LowerBank (l : Attached.Layer) (s : MachineState) : Prop :=
  ∀ j, j < LowerLeaf.chains l → ∀ k, k < LowerLeaf.width l →
    (OwnerCodec.bytes (Reveal.lowerValue s
      (LowerLeaf.markAddr l (LowerLeaf.slot l j k)))).toNat < 2^121 * 131

def nextBank := LowerBank

def incomingBank : Attached.Layer → MachineState → Prop
  | .ht2 => TopBank
  | .ht1 => LowerBank .ht2
  | .ht0 => LowerBank .ht1

def BankFrame (s t : MachineState) : Prop :=
  ∀ a : Word, 0x800000 ≤ a.toNat → a.toNat < 0xff6000 →
    t.getMem a = s.getMem a

def BankPaid (x : Paid) : Prop := TopBank x.old
```

These are statement templates in A5 with the History opens.
Use BankFrame only on intervals that do not build marks.
TopBank.move uses Retained.Kept.of_frame restricted to Retained.Bank.
The exclusive end 0xe40000 + 4·389340 is below 0xff6000.
For LowerBank.move the weaker LowerLeaf.All.Buffer l s t suffices.
Unfold lowerValue, use the three words at offsets 0,8,16 and
slot < chains·width ≤ 1134. Each reserved interval has 27216
bytes and fits strictly within its 65536-byte stride.

| producer | source at producer entry | base | actual slots | consumer |
|---|---|---|---|---|
| HT3 | all 412 leaves | split 0x830000 and 0xe40000 | 412·945 | HT2 |
| HT2 | 0x10f8 | 0x820000 | 21·54 | HT1 |
| HT1 | 0x10f0 | 0x810000 | 22·43 | HT0 |
| HT0 | 0x10e8 | 0x800000 | 21·54 | physical owner opening |

At HT2 use TopBank.marks with the saved 0x1100 leaf bound.
At HT1 take l = .ht2 and Reveal.Lower.two, at HT0 take l = .ht1
and Reveal.Lower.one. Unfold markValue and source. For a valid j
instantiate LowerBank at j and k = width−1−(digit s j).toNat.
Natural subtraction gives k ≤ width−1. The address equality follows
by unfolding slot and markAddr. Retain the actual digit bounds
separately for executing the copy. For HT0 output take j : Fin 21
and d : Fin 54 directly, without reversal. OwnerFinish.bank j d
is the corresponding address. This proves exactly
HeadTrail.Opening.choices, also at OwnerCodec.tip r ps s since
that changes x17 alone. The half, quarter and nonce fields remain
separate obligations.

## 2. Establishing TopBank on the successful boot

Use Signer.HT3Coeff.signer on the actual HT3 leaf call, retaining
Built.outputs as well as the trace. For each k < 389340 put
f = k/945 and r = k%945. If r < 42 take (j,d) = (0,r).
Otherwise take (1+(r−42)/43,(r−42)%43). In both cases f < 412,
j < 22, d < Top.width j and LeafMark.index f j d = k by division
with remainder. Apply (built.outputs f hf).bank j hj d hd and
HT3Disclose.stored_iff. Top.leaves_shape gives length 412 and
Shaped. The selected getD leaf belongs to that list and its
j-th chain has length width j. Thus its d-th node x belongs to
the chain and Small gives x.toNat < 131·2^121. Unfold record
and bytes. Low 64 bits, next 64 bits and the zero-extended bit
128 concatenate to x.toNat by BitVec.toNat_append and division
with remainder at 2^64 and 2^128. This handles both LWU halves.
A Range of store visits alone would not bound their values.

Export the resulting bank on the **same endpoint** as the installed
leaf run. Retain the legacy run being transported, compare its
31165296 steps from the same call state with Built.runs by
Retained.Trace.unique, then transport the state equality. If the
installation uses a different link, first use the same link at
entry or prove the relinking memory equality. Do not invoke legacy
execution uniqueness across distinct images.

Carry Retained.Kept from leaf exit to the HT3 top return. At each
workspace step retain the bank projection alongside CallerFrame
by applying the store proofs to Retained.Bank addresses. Packet,
descriptor, triple and heap writes must finish below or at the
exclusive bound 0x830000. Use HT3.Launch.Group.Lazy.base_end and HT3.Launch.LazyJoin.bank_keep where
applicable, and slot+32 ≤ 0x830000 for record stores,
including the indexed output/tag writes with their own end bounds.
Retain equality on return and register-only steps. CallerAddr
itself omits the split bank. Supply a strengthened top producer

    ∃ tree, BootProof.Returned sk m h roots tree ∧ TopBank tree

at Returned.of_top_back. If using a second canonical computation
to establish this for an existing Returned, compare the paths at
the first top-return cut from the same treeState under h. An
unqualified equality of two ordinary traces of unknown lengths
would not suffice. Keeping the strengthened producer avoids this
comparison.

In Returned.boot extend from_choice and from_counts on their
existing witnesses. Retain the frame of selected_counts on the
split bank, then the narrow, seed, bitmap and token frames.
Use Retained.Kept.trans and rewrite to the actual bothRun endpoint
by the same path finish as Returned.boot. Pass TopBank of that
endpoint beside BootFrame, then rewrite by boot_before_scan as
in BootFrame.front. At first_exact keep the bank through the
resume code to the initial ScanAt [] 0 0. BootSpan, SavedPath.Data
and BootFrame.high in isolation do not imply these facts.

## 3. Selected lower builder supplier

Prove the following stronger sibling of SignerLog.Leaf.build,
keeping all its old conclusions, prices, trace and endpoint.

    b = (s.getMem (LowerLeaf.chosen l)).toNat
    b < LowerLeaf.count l →
    LowerBank l t ∧
    (∀ m, m ≠ l → LowerLeaf.All.Buffer m s t) ∧
    Retained.Kept s t

In application LowerLeaf.chosen l equals Lower.rowSlot (lower l)
by cases l. The three counts equal Lower.limit. Use Saved.row_index
and row_bound, then move along the setup frame to the builder.
No assumption is needed about which mark the following hash will
request. The current leaf is fixed before building its chains.

1. Do the proof at the zero-link LowerLeaf.All.build inside
   SignerLog.Leaf.build. The final relink changes no memory. Use
   the actual cuts, with g = b/12 and i = b%12. The group exists
   also in the short final batch. LowerLeafVisit's Built.visit
   and Cut.visit exhibit ResultLeaf with the same chosen word,
   and Buffer from that leaf exit to the builder exit conditional
   on difference = 0. Use enter.leaf and All.selected to discharge
   this condition. Across groups and the relink retain **other**
   banks directly from GroupFrame.frame and composition. Only
   the current buffer can be touched and the triples end below
   0x92000. The weaker All.Fixed already protects Retained.Bank,
   but omits all three lower buffers.
2. Open ResultLeaf.trace at this leaf. Thread enter.values
   (LeafPoly.Coefficients), x27 = i and x9 = j to each chain j
   along Via.next. The five setup instructions preserve memory
   and x27 (retain AtLeaf.start's register projection).
   Chain.regs and Chain.next give the offset and next digit.
   Coefficient addresses are outside packet, endpoint and mark
   writes. Use PacketExit's memory projection and Body.frame on
   those addresses. At Chain.setup apply LeafPoly.horner_exact
   with evalPoint = 22·i+j+1 < 2^32. The encoded polyAt is below
   P_F = 131·2^121−33 by cases on its coefficient list. Hence
   the three-register value of the initial mark is below the
   required bound by LeafPoly.value_encode.
3. Strengthen Turn with the bound on the **next** accumulator
   at AtMark. In LowerLeafRound.turn_run retain the live proof
   currently discarded by the dash in the hash_run destructuring.
   FoldRound.Represents.value rewrites the three-register value
   to (FoldRound.result a).toNat. The low term is < 2^121 and
   the multiplier of 2^121 is < 131 by the explicit remainder.
   Thus the sum is < 131·2^121 for arbitrary a. Unfold bytes and
   use toNat_append twice to identify it with LeafPoly.value.
   This is a strict bound on the whole value, stronger than
   just checking that the third limb is at most one.
4. Induct over Body.path's ViaMarks. Each Turn.saved stores
   the bounded pre-turn registers since flag = 0. The separate
   final Saved.value writes slot (width−1) even though no hash
   follows. Apply Saved.frame and ViaMarks.frame at earlier
   slots, Endpoint.frame at all mark addresses and Via.frame
   on subsequent chains. Preserve the three words through
   Dispatched (exports triples and loop control), then use
   the Visit buffer equality of step 1. This proves all slots
   including the first and last of each chain. No second run
   or extra query is charged.

The new Turn conclusion can instead be carried as a parallel
predicate on the build derivation to avoid changing old projection
proofs. Plain AtMark only describes ports and pointers. In either
implementation keep the live equation before abstracting the turn.

## 4. The frame between a build and its consumer

For a lower call, the builder has now supplied both the outgoing
bank and preservation of the incoming one. Keep TopBank too.
Add BankFrame to the phase induction and to SearchFrame in
SignLogHeapCaller2752. The earlier Safe projection does not cover
these addresses. The following bounds close the extra store cases.

* In LogHeap sum list_step from zero. Capacities at 0 and 1
  vanish by schedule. Schedule.cap_sum therefore gives
  (lists l (count l)).toNat = 0xc0000 + 72·total l. The three
  exclusive ends for HT0, HT1, HT2 are 0x77e980, 0x7b8880,
  0x7b0840. Monotonicity gives this bound at every earlier
  list end, including both runs and the output pointers.
  Every occupied record, four-byte link and aligned head store
  stays below 0x800000. For heads use the ends of the two
  child record regions plus 512, within their 72·capacity
  spans. The weaker lists_fit at 0xfcf000 cannot justify this.
* Ready.mem at Outside covers the banks. Descriptors, control
  saves, packet and reply are below them. For callbacks use
  high_away on every bank address and Done.frame. For internal
  status four take the special decision_return arm, combining
  Decision.back.frame and its unchanged final memory. Include
  empty, exhausted and failed helper paths. Compose before
  projecting to Report.
* For a selected result t keep the two bounds TopBank t and
  nextBank l t. Use incomingBank l t immediately in sourceBounds
  at stage.first = t. PathWindow.cut_framed gives HT3.PathFrame
  on the way to stage.last. All 36 dst alternatives and their
  second words lie below the banks. In suffixCounted keep the
  reveal frame and pad-only store to pass both bounds to z.
  On a miss stopped_zero gives equality at every address.
  Project the top bound to the actual treeRun state with the
  same Prefix.finish rewrite used for HasCounts.
* For the owner opening keep the physical HT0 buffer from the
  ring entry through menu setup, owner allocation, head clearing
  and the first physical seek. For later owner passes retain
  TopBank through every possible failure. Menus, guard state,
  stack and reply are disjoint from these banks. In particular
  the generic Bounds.slot_range allows writes below 0x800200,
  which overlaps the first HT0 entries. Use the **installed**
  LogRows.caps = [0,12250,2640,1250] followed by the height
  suffix [616], [162,274] or [162,77,211]. From RowsTrace and
  rowEnd_succ, row q allocates 2^q·72·cap[q] starting after
  earlier rows at base 0x104000. For heights four, five and
  six the weighted sums are 54916, 56420 and 63620, giving
  exclusive ends 0x4c9520, 0x4e3c20 and 0x562520.
  Keep these static begin and limit identities through Update
  and install. The 128 four-byte heads of children 2 and 3
  start after their 32·12250 record bytes and fit before the
  next frame. Apply Cleared.other with those actual addresses.
  For a batch carry its entire output end g.d+4·g.cap within
  its installed allocation and use Last.memory. A bound on g.d
  alone misses the output. Apply the same argument to refill
  and failure stores and use callback Away directly. This is
  a memory proof on the physical run, independent of any cache
  contents. At the first seek project LowerBank .ht0 to choices
  by §1, retaining it further through the opening if needed.

## 5. Exact changes to the induction and A5 statements

Use strengthened siblings, so all old projections on an actual
run are still available. In the indexed path define

    ScanB entry tree h mark fs i j s :=
      ScanAt entry tree h mark fs i j s ∧ TopBank s

Keep Carry, SavedWord, StableWord, retryExtra, Agreement, sourceBounds
and the old Paid data unchanged. Enlarging retryExtra globally
would require the new addresses to be Safe in old generic proofs.
Instead use the following substitutions consistently.

1. In IndexedScan.Edge, IndexedFuel.Progress (failure only),
   PaidProgress, IndexedChoice.SelectedPaths, IndexedFront and
   issue_fuel substitute ScanB for the ScanAt argument or result
   at exactly the same indices and states. Use these variants
   through BootPaths, BootProof.paths, BootFrame.front and
   IndexedFront.stops. Restrict SelectedPaths.paid's producer and
   the lower body obligation to BankPaid x. Do **not** project a
   theorem quantified over ScanB to one quantified over arbitrary
   ScanAt. The final stopped/gaveUpCap statement is unchanged.
2. Prove the Edge variant inside ScanAt.edge. On pick none use
   the route equality with reply and direct_exact. On a history
   rejection use Advanced.outside and marked_exact. Carry the same
   bank through skip_steps and restore_steps by their memory
   equations. Only i increments. On selection Paying.outside
   (inherited from Advanced) transports the split bank to x.t.
   All its words are outside the salt packet. Attach the bank
   of the original s to the resulting Paid as BankPaid x.
3. In ScanAt.attached apply Stores.attached_frame' at Unwritten
   bank addresses, then use HT3.PathFrame through the HT3 walk.
   Have launchOfBounds additionally take BankPaid x and return
   TopBank w alongside Launch x d w. Keep the original launchGoal
   for its older, weaker conclusion. TopBounds x.tree alone cannot
   supply TopBank x.old.
4. Add TopBank z and nextBank l z to the physical handedStep
   result. Use the stronger step throughout priorTo, nextReady,
   incoming and history. Take TopBank w beside Launch at
   entryOfIncoming. Enrich Entry with TopBank s and incomingBank l s.
   At HT2 these are the same proof. At HT1 and HT0 project the
   immediately preceding step at z, using the actual suffix
   endpoint, not its pre-reveal state u. In Aligned/productOfReturns
   and ProductAt retain TopBank t for both tags and nextBank l t
   for selection, together with the old selected sourceBounds.
   Equivalently pass the bank conclusions separately to
   productOfReturns on its named t. Apply §4 in lowerBodyFromReport.
   Its conclusion adds TopBank (treeRun x.h u l).1 beside HasCounts
   and uses strengthened nextReady. On the owner side extend history
   to return TopBank z and LowerBank .ht0 z at the ring entry, and
   take these through the physical owner producer. No bound on
   arbitrary hypothetical cache states is needed.
5. In ComparedVisit change the last clause to

       ∀ f, T.outcome h p = .inl f →
         HasCounts (runPrefix h w f).1 ∧ TopBank (runPrefix h w f).1

   For third, second, first take the respective HT2, HT1, HT0
   actual failed treeRun projections. On owner take the failed
   Issue.chain endpoint. The selected stages on the way there
   carry the bank via handedStep. This leaves Ends, RetryFrame
   and reached_end alone. Pass the second projection to
   retry_progress, Progress.failure and failure_exact as an
   extra premise at the failure site. If using Back.exit and
   LogCap.failure instead, pass the same premise beside Back or
   Carry, with caller_zero's equality. A true caller tag four
   terminates. An internally refused callback returning zero
   follows the normal failure rule.
6. In failure_exact keep the new bank through Scan.write by
   mem outside history_band, then reenter_mem at every bank word.
   Pair it with restored_scan at precisely the returned reenter t.
   The result is ScanB ((p,f)::fs) (i+1) (j+1) whenever active.
   In issue_fuel the skip and failed-paid recursive calls now
   receive ScanB directly. Success and inactive exits have no
   next scan. All ExitLink costs, reserve, history transitions
   and stopped conclusions remain as before.

A useful regression test is to erase only TopBank at the scan
boundary. SignLogA5Bank.badFirst then explains why per-stage
reasoning alone is insufficient. Erasing only nextBank after
HT0 loses Opening.choices for all 1134 alternatives, even if the
copied menu fields are known. Neither test claims existence of
a complete invalid execution.
