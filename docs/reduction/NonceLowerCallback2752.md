# Identifying physical lower callbacks and their reads

At ad8c6bb49. Use the opens of SignLogPathCut2752 plus
TargetStages.Issue.observe in the first section. This resolves the
comparison at two successful searches with eligible entries and
common incoming target. The final step connecting a receipt to the
particular stages of its search is a separate obligation.

## Return address uniqueness

~~~lean
def HitAt (h : Hash) (l : Layer) (s t : MachineState) (i : ℕ) : Prop :=
  Prefix image h (stop l) s t i ∧ t.pc = resultPC l ∧ t.getReg .x10 = 1 ∧
    ∃ r k a, Inputs l r k a t

theorem hit_departed {h : Hash} {l : Layer} {s t : MachineState} {i : ℕ}
    (hit : HitAt h l s t i) (n : ℕ) (pos : 0 < n) :
    (observe image h (stop l) n t).1.pc ≠ resultPC l

theorem hit_unique {h : Hash} {l : Layer} {s t v : MachineState} {i j : ℕ}
    (a : HitAt h l s t i) (b : HitAt h l s v j) : i = j ∧ t = v
~~~

Here is the finite control check for hit_departed. The three
result PCs are 0x1c88, 0x1e10, 0x1f74. Neither windows nor
revealWindows contains any of them. In particular the reveal range
starting at 0x1f0c contains 26 instructions and ends just before
0x1f74. The check in Lean is by cases on l and decide on membership
at resultPC l. The same cases show that callPC l plus 8 or 16 is
different from resultPC l.

Keep the three individual Prefix.ordinary proofs in selected_both
of SignLogPath2752. At fuel one and two the first component is
respectively the state at callPC l plus 8 and plus 16 by evaluating
the corresponding prefix with zero residual fuel. At fuel 3+m
apply the three-step prefix with residual m. As in cut_framed,
the new state u has Inside by start and a Steps run of Signer.image
to a state at successPC l by Lower.to_reveal_framed.

Strengthen before_reveal in SignLogPathPrefix2752 with the conjunct

    ∀ m, (observe image h (stop l) m s).1.pc ≠ resultPC l.

Use the same induction on Steps, with s now its moving initial
state. At refl the initial state is at successPC l, hence an
Endpoint. Apply Endpoint.observe_eq at every fuel and the finite
PC check. In the step case the reveal branch is already impossible
by remain and avoid. In the windows branch, fuel zero sees s,
excluded by the windows check. At positive fuel use the existing
Prefix.ordinary with residual fuel one less and the new induction
hypothesis at the successor. This proves the conjunct for u and
completes hit_departed, including arbitrarily large residual fuel.

For uniqueness suppose i < j. At fuel j from s the second prefix
with residual zero gives state v. The first prefix with residual
j−i gives a state away from resultPC l, contradicting b. Reverse
roles for j < i. With equal lengths use zero residual on both.
This argument requires no bound on the difference in path lengths
and does not treat resultPC as a stop.

## Physical instance of the common heap

Use Payment.Search on each side with one, its actual Entry, Launch
and the hypotheses in the one-layer proof of
[NonceUpperAcross2752](NonceUpperAcross2752.md). Take hit from
Search.tag.mpr on the left. Repeat that proof through obtaining
tag = some G. Retain the left physical FinishRun from together.
Invoke its universal continuation also on the **right physical**
seek from setupSeek, using its caller and CallSide.atSeek directly.
This is permitted by Together in SignLogLowerReturnLoop2752, which
quantifies over every seek state with Side. Keep Won from both
results. On the right replay only the suffix prefix under the right
hash by Issue.replay on rs, exactly as for the model. There is no
transfer of SelectedUpper or of Archive under a change of hash.

On each side separately concatenate its Builder.path, setup prefix
and physical suffix. This starts at that Search.entry's s. The
frame from s is ready.frame.trans run.frame as in lowerReturnsOfRecords.
From Won.shared with itself choose Picked at the actual place. Apply
Picked.inputs with entry.req.toSaved.move (frame.frame Offers.extra_safe)
won.base and cursor from frame at 0x1908 followed by entry.req.cursor.
The address is Safe by its first clause. This gives HitAt at the
constructed state. The given search gives HitAt too by Search.path,
report.back, one and report.selected with the identical Saved and
cursor argument in Search.pass. Apply hit_unique within each side.
The two given callback states now satisfy Won l I G with the very
same I and G. Neither their starting machine states nor their hashes
need agree across the two sides.

## All levels of the selected trail

In LogHeap.Logical with the opens of SignLogHeapOppTip2752 and
Signer.Scan, Attached (lower), Attached.Route (Picked) and Traverse, use the following
target. Qualify row and depth by Attached.Route.

~~~lean
theorem picked_words {l : Layer} {I J : Inputs} {G : Heap}
    {v x : MachineState} {p : Place} {a b : Lower.Pairs}
    (left : Won l I G v) (right : Won l J G x)
    (av : Picked p l a v) (bx : Picked p l b x) :
    ∀ j ≤ Attached.Route.depth p l,
      a j = b j ∧
      ∀ c ∈ [(a j).1, (a j).2], ∀ d ∈ ([0,8,16] : List Word),
        v.getMem (c+d) = x.getMem (c+d)
~~~

Here Inputs is LogHeap.Logical.Inputs, the triple and tree data
of Won. Unpack both view fields, obtaining root states t and u.
Use the explicit construction in opp through tv and tx. It gives
trails at v and x for the very same P = pairsOf l p t. For each
state separately show that the given Picked pairs equal P through
depth. At depth the two register equations determine both components.
From equality at j+1 the chosen pointers coincide by the definition
of Lower.chosen. Apply children at that same state and use both
trail.next equations to get equality at j. This is descending
induction on depth minus j. No equality beyond depth is claimed.

Now pairs_slots at t with left.links supplies a Slot for either
component of P j. Use view_words for v, words_eq between the two
realizations of G, and view_words backwards for x at this very slot.
Their three projections give offsets 0, 8 and 16, simplifying c+0.
The argument covers depth zero as well.

At j = 0, Lower.nonce takes the low half at offset 16 on the chosen
component. Lower.label uses offsets 0 and 8 on the other component.
For PathWire.lowerNode at q < count take j = count−(q+1)+1, which
lies between 1 and depth by PathWire.lower_count and Attached.Route.row_eq for the
stage. Use offsets 0 and 8 on the sibling. This gives equality of
the raw pair before encoding. In each application rewrite the
right pair using the equality at j and split on the common route bit.
Apply these conclusions separately at ht2, ht1 and ht0 with the
incoming equalities of NonceUpperAcross, using Search.tag at each
left handoff. The result applies to any picked pairs at the actual
callback states, including the pairs chosen in Search.pass.
