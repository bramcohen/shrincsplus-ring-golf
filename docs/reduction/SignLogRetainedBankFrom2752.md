# HT3 marks from first seek through the paid scan

A size bound alone cannot identify a retained mark. At a single mark
index the values zero and one both satisfy the strict bound in TopBank.
The high-memory clause of ScanAt starts at 0xff6000, above the two
retained arrays. We add the following invariant to the actual driver.

    structure BankFrom (tree s : MachineState) : Prop where
      small : TopBank s
      kept : Alias29.U2752.Retained.Kept tree s

Use a separate ScanKept = ScanAt ∧ BankFrom tree s. Its projection
to ScanB retains ScanAt and small. The scan at selection supplies
PaidKept x with field bankFrom : BankFrom x.tree x.old for that Paid. Keep Paid itself unchanged
because arbitrary ScanAt inputs in the independent reachability theorem
need no such premise. Within a visit carry BankFrom old s and compose
its kept with bankFrom.kept when returning to the scan or reading a
selected mark. For the initial move to the top output, Launch.bank
already gives the bound there. All existing consumers of the magnitude
bound may project small. The reference state at every ScanKept is the
original tree argument of the scan.

## Initialization

At the joint leaf return use HT3Coeff.returned on the very Returned
witness of TopStart.builder. For every f < 412 it gives Output for
idealLeaf, including both the retained marks and the terminal triple.
The first insertion's AboveRecord and Parent.keep protect both mark
arrays. BelowHeap and Parent.keep protect all triples. Strengthen
TopStart.builder by Kept for the arrays, so Output.keep with k = 412
gives the same table at the first seek. The actual walk writes preserve
the arrays to its successful return by WalkWrites.fromSeek.

For any successful return with the boot prefix, selected_counts,
narrowing and seed setup give a BankFrame to the next boot stop.
These are the same frame equalities used by banksAfterChoice, before
applying StartupBanks.move. Composing the entry, return and choice
prefixes within the cycle limit and applying Prefix.finish identifies
that stop with the first component of bothRun. Apply this twice,
once to the actual walk and once to Paid.returned.trace. Reversing
one array equality relates the two return states on every retained
mark without requiring their entire memories or stopping times to
coincide. The first scan's setup preserves those words by first_mem.

## Retry induction

BankFrom moves along Kept by TopBank.move and transitivity. Each
BankFrame supplies Kept.of_frame because both arrays lie between
0x800000 and 0xff6000. A direct or marked skip uses the same frame
already proved in again_exact. The paying transition to the top
output uses attached_kept followed by output_kept. A lower builder
preserves the arrays by its lead stores and All.Built.fixed at
addresses at least 0x830000. Its heap setup and seek preserve them
by the combined bank frame in lowerReturnsOfRecords. These equalities
are available on success and failure. The successful handoff and
the failed test both have highFrame, so the strengthened result
passes to the next entry and to the halted state. Carry BankFrom
in handedStep and hence through the final handoff to the ring.
The owner failure composes the retained prefix, paired retry and
ownerCutKept. Thus all four failure alternatives in launchVisit
carry the same reference through runPrefix. The log and reentry
frames in failure_exact and ScanKept.reenter complete the inductive
step. The decreasing fuel proof and scan costs are unchanged.

In particular the successful upper callback of the selected HT2
stage sees exactly the HT3 marks of that one idealLeaf output.
The triple and marks can now share one endpoint table.
