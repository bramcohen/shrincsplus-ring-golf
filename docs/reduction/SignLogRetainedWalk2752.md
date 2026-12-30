# Matching the physical walk to the retained top copy

For any Paid x and Launch x d w, obtain r and t satisfying

    FirstSeek x.sk x.m x.h r ∧ WalkReturn x.h r t ∧
    t.getReg .x10 ≠ 0 ∧ SavedPath.Data t d ∧ Inventory t ∧ Paired t ∧
    ∀ j, 2 ≤ j → j < 824 → InList t j (SaveTop.source t j).

Use jointReturn with x.sk, x.m and x.h. Prepend enter_quiet. A zero
flag implies missExcludesBoot, contradicting the boot endpoint from
x.returned.boot. At a hit use jointHit and from_choice, then append
leave_quiet and the prefix to the seed endpoint. The budget is bounded
by the same inequality as in resultOfPhysical. Prefix.finish identifies
the state with the first projection of the evaluated bothRun. Hence
the two trees have SavedPath.Data at one state.

For Data t b, Data t' b and Data t' d, prove Data t d. At each index
from 2 through 823 inclusive, compose the low and high equations from d
back to t', then b and t. Do the same for the metadata word at a tip.
At an internal row the relocated child addresses follow directly from
the copy in d. Keep the table of d. Apply this with t' = x.tree and
the copy transported via Launch.hit.saved. This argument requires no
identification of arbitrary returns at the program counter 0x1010.

BootEvents.inventory gives the inventory starting with first.loaded.
For an early root offer use its two memberships and Paired, since
the return preserves the pointers and memory. For a late scan, pull
back the inventory through return memory equality and use RootRows on
the two output lists at the indices of Accepted.first. InList.source
gives 8-byte alignment. Thus TopSeek.word_eq_getWord32 converts each
label at offset 24 to the read in Accepted.first.hit. Preparing the
scan only sets registers. Finally apply source_mem to those two
memberships and the inventory's Records. The path now refers to
physical slots in the very execution that produced the creations.
