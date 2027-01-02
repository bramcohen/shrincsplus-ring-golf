# HT2 entry from an isolated top walk

For Entry x d w .ht2 y u s, any hash f and either
p = baseAt x.p .ht2 or p = chosenAt x.p .ht2, write
m = start x.v p y .ht2. The desired witness is

    ∃ t n c, SameCall f .ht2 s m t n ∧ n ≤ 5523 ∧ c ≤ 5634 ∧
      Steps image m n c t ∧ HT3.Output p.2.2.2.val m t ∧ HT3.PathFrame m t.

## Stored heap and moduli

Returned.boot gives the actual BootFrame and the time needed for
startup_eq_first. BootFrame.path is SavedPath.Data at the boot stop.
The first scan preserves both saved regions by first_mem, so transfer
gives SavedPath.Data x.tree x.v. The normalized pay writes only the
two words beginning at 4104 and the four beginning at 4160. Both
regions [0x50040,0x56700) and [0xffb300,0xffb3d0) avoid them and
satisfy Stores.Unwritten. Transfer again through attached_frame' to
get Data at m. Its children and table.top projections suffice for
the walk. The synthetic decode lemma gives the row and initial
cursor, and paid_decode gives the PC. Stack base is unchanged.

## From ordinary steps to a stopped prefix

For this argument only, form an auxiliary code list by setting the
instructions at addresses 0x1d68, 0x142c and 0x136c to the invalid
word zero. Use the list indices (pc - 0x1000)/4. These are exactly
the three HT2 stop PCs. Neither the 80 words starting at 0x1b48
nor the 18 words at 0x151c intersect them. Thus the unchanged two
CodeAt checks give WalkCode on the auxiliary image.

Apply to_ht2_framed_of_code there. A successful fetch is aligned,
in range and outside the three replaced indices since zero cannot
decode. Its instruction is exactly the one in the log image. In
particular the current state is outside stop ht2. By induction on
the ordinary execution, retaining the very same instruction and
ordinaryStep equation, obtain both Steps on the actual image and
Prefix at any hash f. Apply ordinaryTrace for the empty trace.
This works also at indirect returns from the divider without
requiring a syntactic classification of possible jump targets.

Finally Output.index and Entry.treeWord give the same tree word.
Output.frame protects the two seed words and Entry.seed gives the
same seed. Output.pc, link, base and pad supply the remaining fields.
This supplies SameCall.build at HT2 with the actual step count n.
