# Inputs from the retained stage

W21.145 specializes NonceBuilderInputs2752 at 1ad5fd4d7.

~~~lean
theorem StageReturn.builderInputs {x : Paid} {d s t : MachineState}
    {l : Layer} (a : StageReturn x d l s t) :
    seedWords s = seed128 x.sk ∧
    (s.getReg .x11).toNat = treeNumber x.p l ∧
    treeNumber x.p l < treesL (LowerLeaf.layer l)
~~~

For each of 24 and 16 the extra field of a.req and the seed field
of x.scan.carry reduce the memory read to x.entry as in Entry.seed.
Apply StartupGuard.initial_inputs for the signing submission at indices
3 and 2. The adjacent extracts of width 64 start at 192 and 128, so
BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' joins them to
the extract of width 128 starting at 128. This is the same bit identity
as in NonceBuilderInputs2752. Each run retains its own seed.

Use the proof of Entry.physicalTree with a.req. For ht2 the last
coordinate is below 412. For ht1 the preceding coordinate is below
512, giving at most 511 + 512 × 411 = 210943. For ht0 the next
coordinate is below 992, giving at most 991 + 1024 × 210943 =
216006623. These maxima are strictly below the three treesL bounds.
No relation between the work buffers is required.
