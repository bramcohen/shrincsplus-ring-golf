# Live HT3 walk from the first seek

This supplies the path component of SignLogPhysicalBoot2752.
On W2 `454837b08e` use the writes route of SignLogWalkWrites2752
through the final root scan. This route has enough room even without
the joint potential needed on the alternate Low continuation.

## A segment that reaches its postcondition

In ShrincsGolf.Riscv take the inductive rules next, steps, hash,
weaken of FixedSegment with the same indices, naming the result
LiveSegment. Omit closed. Induction on the first proof gives bind
with additive budgets, using associativity at steps and hash and
monotonicity of addition at weaken. Another induction forgets liveness
to a FixedSegment. There is no general converse. At an address with
missing fetch, closed (.miss hf) would give a FixedSegment even to
False. Thus asking for a new postcondition in a theorem returning
only FixedSegment cannot recover this fact.

Use the following exact projection for any target image and stop.

```lean
theorem LiveSegment.prefix
    (path : LiveSegment im h post s b o)
    (site : ∀ v i, fetch im v = some i → ¬ stop v ∧ fetch target v = some i) :
    ∃ t n, post t ∧ n ≤ b + o ∧ Prefix target h stop s t n
```

For an ordinary Steps fragment fold Prefix.ordinary at each source
with site and append by Prefix.trans. Its length is bounded by
Steps.le_cycles. At hash use site, Prefix.hash and Query.blocks_pos
for the single instruction. At next take length zero. At weaken
retain the same endpoint and length. The existential is over the
actual intermediate state in every composition.

## Producing the stronger witness

Strengthen tip_saved, pair_saved and then_twins, the tip events and
pair_insert by using the same constructors. The two stores are each
one actual hash preceded by prep and followed by reply and store.
The twins are ordinary. For FixedBatch strengthen the Reports trace
at endAt, before and ask. These are respectively ordinary steps,
prepending steps and prep followed by the actual hash. Use the
same stronger report in filter, turn, request, walk, begin_walk and
batch. Keep the compatibility projections at callers which use only
FixedSegment. No change to the arithmetic or iteration counts.

Use these stronger witnesses throughout SignLogWalkWrites2752.
The other cases use only live constructors. Keep ExtendsWrites on
the same endpoints and use the actual response in each recursive
call. In particular, take the following type at the last stage,
with the code and Loaded arguments of walk_loaded_writes unchanged.

```lean
LiveSegment im h (AtScanOrReturned 0x5808 ra r) r 132938 3674825977
```

Instantiate im at HT3Clear.restricted, ra at 0x1010. The call, seek,
tip and twin blocks are restricted as in SignLogHT3Span2752.
Restrict TopBatch.signer_at and the matched batch windows the same way.
HT3Clear.forced on a successful fetch gives Inside and equality to
the legacy fetch. Inside excludes both 0x11cc and 0x1238.
HT3Clear.fetch_eq gives the installed fetch by transitivity.
This proves site, including at return instructions whose *target*
can be outside the window.

A direct TopCall.Returned already has the requested return PC.
For Last.Ready use HT3.Last.pick then HT3.Last.terminal with the
same restricted code. With both lengths at most 7183 their ordinary
steps are at most (8·7183+6)·7183+15 = 412807025 by multiplication
monotonicity. Use the precise returned pair on success and the
zero flag on miss. The terminal is ordinary and consumes no blocks.
Its postcondition must retain the actual selected pointers for the
separate occupied-cell argument. Hence the whole walk uses at most
132938 blocks and 4087633002 ordinary cycles.

## Prepending launch

SignLogHT3Span2752.bounded_signer_span already gives Within on the
old image for the whole launch, including its one stored tip.
At residual fuel zero the evaluated state is the Loaded endpoint
and the exit is unfinished. For each earlier length j, unfinished
follows by stability. Split at j and unfold one instruction. A fault,
missing fetch or rejecting ECALL would violate unfinished at j+1.
Use Within at j to exclude either and HT3Clear.fetch_eq to transfer
the successful step. The same input and deterministic h give the
same hash write in both executions. Induct by appending one Prefix
to obtain a live installed Prefix ending at the supplied endpoint.
The length is at most 31226465, so the total is at most
31226465 + 132938 + 4087633002 = 4118992405 < 4416094483.

This separates the instruction witness from the remaining hit data.
The same execution must retain the startup frame, stack, log and
selected sources. In particular WalkWrites is used on the same
endpoint as the selected-cell induction in SignLogHT3SelectedRoots2752.
There is no inference from a bound on an independently chosen walk.
