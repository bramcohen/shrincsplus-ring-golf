# Physical boot, including a zero return

On W2 `454837b08e` with W17 `a7dbb87603`, the following one-run
interface suffices both for SignFloor.BootGoal and for the universal
Retry.A5.returnedRootsGoal. No generated key, abstract top result,
comparison execution or successful signature is a premise. Use
LogCap.BootProof, Signer.Scan and SignerLog.Scan.CapBootRange.

```lean
def PhysicalTop : Prop :=
  ∀ (sk : SecretKey) (m : Message) (h : Hash), ∃ t n,
    n ≤ 4416094483 ∧
    Prefix SignerLog.image h either (Signer.Entry.treeState (tailEntry sk m)) t n ∧
    t.pc = 0x1010 ∧
    (t.getReg .x10 ≠ 0 →
      Chosen (tailEntry sk m) (Signer.TopTokens.mark (chosenPair t)) t ∧
      t.getMem SignerLog.Log.LOG = 0 ∧
      (∀ x : Word, x = 16 ∨ x = 24 → t.getMem x = (tailEntry sk m).getMem x) ∧
      BootSpan (tailEntry sk m) t ∧ ∃ c, HT3.Opening.Roots t c)
```

Here HT3.Opening means Signer.Scan.HT3.Opening. Prefix uses the
two stops 0x11cc and 0x1238. The top return itself is at neither.
For the proof it suffices to first establish the following proposition
at each sk,m,h. Write u for (evalWithAnswerFn h (bothRun sk m)).1.

```lean
( (∃ t, SignerLog.CapIssue.Arrived (tailEntry sk m) h t ∧
     t.pc = 0x1010 ∧ t.getReg .x10 = 0) ∧ ¬ bootStop u ) ∨
( ∃ t c, BootFrame (tailEntry sk m) t h (chosenPair t) u ∧
    BootSpan (tailEntry sk m) u ∧
    (evalWithAnswerFn h (bothRun sk m)).2.steps + 33 ≤ CYCLE_LIMIT ∧
    HT3.Opening.Roots t c )
```

## Both exits

Prepend the four steps of enter_quiet to the supplied Prefix.
In the miss arm evaluate the result at residual fuel zero and apply
CapIssue.stopped at that fuel sum. This yields Arrived without any
hypothesis about hitting the abstract root. To prove the second
conjunct, follow the installed BNE at 0x1010 with zero x10 to 0x1014,
then JAL to 0x136c. The two ADDI instructions of installed.exit set
x5 and x10 to 1. Compose the four Prefix.ordinary facts. All four
sources avoid either. At 0x1374 the ECALL with mode one is an Endpoint.
Apply Prefix.finish at CYCLE_LIMIT, since 4 + n + 4 fits. Thus u has
PC 0x1374, excluding 0x11cc. This extra exclusion is essential for
the universal A5 conclusion.

In the hit arm use p = chosenPair t and compose leave_quiet and
from_choice with pair equality rfl. At the BootFrame endpoint use
Prefix.finish at either's first disjunct with total
4 + n + 1 + (j + 3619), j ≤ 51860. Even adding the final 33 fits
4416150000. Project the state and ticks to obtain the right disjunct.
This is the prefix part of Returned.boot. Neither TracePrefix nor an
equality to the query list of root scanFull is needed for these goals.

Apply boot_before_scan. Use Roots.selected.left and .right to rewrite
the two source addresses and Original.label.read to identify the two
labels in chosenPair t. Original.label.bound gives the strict bound
131 times 2^120 on each, so Top.quotient_lt supplies both StoredRoot
inequalities. Use frame.tokens for this same pair, frame.log and
logInv_nil, BootSpan.pads and the saved data to form Carry as in
SignLogFloorBoot2752.bootOfTop. Apply boot_front and unfold startup
to obtain the successful arm of CapIssue.Boot. At 0x11d8 the actual
instruction is the helper call 0x1fd021ef. SignLogCapBootFront2752
uses start_call, helper_steps, suffix, restore and guard for 33 steps.
The old 0x02000d37 window and the 28-step uncapped proof cannot be
used. This gives `PhysicalTop → SignFloor.BootGoal`.

## All Returned witnesses, without uniqueness of a visit to 0x1010

Let a proposed Returned have tree t' and pair p'. Its .boot gives
another BootFrame at exactly u by deterministic evaluation, so the
miss case above is contradictory. Let A and B be the two frames'
SavedPath.Data at u. For each i from 2 to 823 the low and high words
at SaveTop.source t i and SaveTop.source t' i are equal by
`(A.saved i lo hi).low.symm.trans (B.saved i lo hi).low` and the
corresponding high equation. The setPC operation is invisible to
memory. For i ≥ 412 apply leaf the same way for the complete third
word. For internal nodes the saved links were relocated, so do not
claim equality of their old third words or of the source addresses.

Induct on v : VT, generalizing i, for

```lean
Original t i v → Original t' i v
```

under A, B and the bounds on source addresses from Returned.chosen.
Each constructor supplies the index range. Rebuild SourceLabel
with the candidate's valid address, unchanged numerical bound and
the two label equalities. In the low case transport extractWord32
along the third-word equality. In the up case recurse at 2*i and
2*i+1. Apply to both roots. Thus the *same* pair c works for t'.
Apply boundsFromReturnedRoots, boundsFromReturned and launchFromBoot.
This proves `PhysicalTop → returnedRootsGoal ∧ launchGoal`.
The quantifier over all Paid records is preserved.

## Producing the physical premise

Use the actual live walk on the installed image. Strengthen each
physical segment with the prefix at either while constructing it.
At a root selection retain the two record indices in their frame-2
and frame-3 pools. For each occupied index carry its bounded 128-bit
label and either its low nonce below five at a tip or the two pointers
to occupied indices of the child pools. At insertion take both indices
from the matched records and preserve all prior occupied words by the
disjoint output and append facts. At an early selection use the
current prefixes of the lists. At a final selection use the completed
lists, including the batch output. Descend from x17,x18 using the low
and high halves of word three in SaveTop.source. For indices below
412 both children lie in 2..823 and have strictly smaller 824−i.
At 412..823 use the tip case. This constructs Original and gives
Chosen.bounds by Roots.selected.valid. Preserve startup words and
the untouched loader cells through this very execution. A closed
FixedSegment or a cost-only WalkEnd cannot supply these witnesses.

Keep the distinct bank argument alongside the above. At the loaded
seek w, use BootZero.initial, the loader frame and startupOfBuilt at
the coefficient builder endpoint. Carry StartupBanks across the
remaining launch steps with StartupBanks.move. With Loaded .sign
at link 0x1010 and stack 0x18d0, WalkWrites w t and the actual
copy, token, count, narrow and seed witnesses, apply firstFromSeek
at installed. This gives ScanB and LowerBank .ht0 on the same first
scan. A5.launchGoal itself takes TopBank x.old explicitly. No
projection of arbitrary ScanAt supplies it. For A5 actual coverage
one still needs the stronger common-query and abstract result
correspondence of SignLogHT3HeapReturn2752.
