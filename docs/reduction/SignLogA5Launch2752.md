# HT3 input required by A5 launch

The projected Chosen.bounds says only that each source pointer is
aligned and in range. For example, an aligned source 0x80000 for
slot 412 with low metadata word 5 satisfies SaveTop.Source while
violating nonce < 5. Changing a leaf's metadata does not affect the
source recursion at any earlier index. This refutes the inference
from address validity alone. It does not refute Paid, which includes
the actual execution trace. The trace must be connected to the
values stored by the HT3 builder.

Use these two value bounds as the interface to that producer. Write
src i for SaveTop.source tree i. In Retry.A5 define TopBounds tree
to mean, for 412 ≤ i < 824, the low 32 bits of memory at src i + 16
are less than 5, and for 2 ≤ i < 824, the two-word value at src i is
less than 131 times 2^120. The latter can be restricted to siblings
of leaves. The implementation takes it on that range only.

```lean
theorem launchOfBounds (x : Paid) (bounds : TopBounds x.tree) :
    ∃ d w z c, Steps image x.t z c w ∧ z ≤ 5833 ∧ c ≤ 6058 ∧ Launch x d w

theorem boundsOfRoots {tree : MachineState} {c : VT × VT}
    (roots : HT3.Opening.Roots tree c) : TopBounds tree
```

Use ScanAt.attached and ht3_run with the actual decoded state.
Carry.path and AttachedEntry.saved identify every copied record
and the decoded table. For r below 412, leaf r is in [412,824).
Its sibling at level zero is the adjacent index, in the same range
because both ends are even. Thus Saved.leaf supplies the exact
nonce word and Saved.low and high supply the sibling. Zero extension
of the low nonce leaves its value unchanged. To obtain the two
bounds from Roots use strong induction on the index. Roots gives
slots 2 and 3. For larger indices the parent at floor(i/2) is below
412, hence Original forces an internal node. Select its left or right
child by parity. At a leaf Original excludes the internal constructor
and gives the nonce bound. SourceLabel.read identifies the assembled
128-bit label with the bounded node.

For the opposite quotient split the offset into 0 and 16. In either
case decode_pack preserves the two words, and Carry.stored bounds
the corresponding quotient. The witness pair in StoredRoot need
not be identified with x.roots. The very same decode_pack transfers
the HeadTrail pads. Carry.pads directly gives all 36 old path pads.
Retain the outputs of initial_request and ht2_counts_word on the
actual path. Add 310 and 424 to the two walk bounds. No successful
halt is assumed. To remove TopBounds in launchGoal one still needs
the HT3 boot producer for the tree identified by Returned.trace.

## HT3 boot handoff

In SignLogA5BootGoal2752 use the following exact obligations.

```lean
def topBoundsGoal : Prop := ∀ x : Paid, TopBounds x.tree

def returnedBoundsGoal : Prop :=
  ∀ sk m h roots tree, LogCap.BootProof.Returned sk m h roots tree → TopBounds tree

def returnedRootsGoal : Prop :=
  ∀ sk m h roots tree, LogCap.BootProof.Returned sk m h roots tree →
    ∃ c, HT3.Opening.Roots tree c

theorem boundsFromReturnedRoots (pr : returnedRootsGoal) : returnedBoundsGoal
theorem boundsFromReturned (pr : returnedBoundsGoal) : topBoundsGoal
theorem launchFromBoot (pr : topBoundsGoal) : launchGoal
```

Only topBoundsGoal is required. The other propositions give sufficient
alternatives. Project x.returned for the actual tree, use boundsOfRoots
on the existential witness if needed, then apply launchOfBounds at x.
The Roots of SignRouteRootFields specifies allocation limits for lower
trees. SignHT3SavedSource uses HT3.Opening.Roots as an input.
