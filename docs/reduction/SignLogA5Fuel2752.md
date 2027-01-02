# A5 scan induction with the retained bank

For each fixed sk, m, h, p and tree, assume the model root is some p
and BootProof.Returned sk m h p tree. Then a missing output of the installed
signer implies

```lean
stopped (capDriver (jobPhys (mark p) (visit sk m)) m (tailEntry sk m)) 0 0 [] h = 1
```

This uses the following strengthened fuel lemma at arbitrary scan history.

```lean
theorem issueFuelB (loaded : Loop.Loaded entry m)
    (paid : PaidProgressB entry tree h mark V)
    (d : ScanB entry tree h mark fs i j s)
    (ok : Issues entry h m mark V n i j fs) :
    Succeeds SignerLog.image h s (reserve i j)
```

1. At a selected call, use SelectedB and Started.visit_eq to replace the
   actual visit by its isolated outcome. Success uses the launch link and
   the successful comparison. On failure f, reached_end gives a prefix
   of length k with k+45 ≤ b. The launch costs a, with a+b+5 ≤ 2839000000,
   leaving 50 steps for failure_exact. The prefix frame carries the index,
   paid count, history, saved path, tokens and pads exactly as in
   retry_progress. Take counts and TopBank at this same failed state
   from SelectedB. For an active successor failure_exact then supplies
   ScanB on ((p,f)::fs, i+1, j+1). This is PaidProgressB.
2. Split the physical scan edge by the digest gate and log test. On
   a missed gate apply Banks.direct_exact and on a marked hit apply
   Banks.marked_exact. Both return ScanB on (fs, i+1, j) when active.
   A selected unmarked hit gives payment from the original ScanB.
   The prefix costs at most 471 steps in all cases.
3. Induct on the fuel n of Issues, generalizing the history, counters
   and state. Zero contradicts activity. In the successor case Issues.next
   gives the same selection and result, including activity whenever the
   model continues. On a skip charge 471 and on a paid failure charge
   471 + 2839000000, exactly the decreases of reserve. A paid success
   fits in the same amount since i < 2^25 and j < 15.
4. For the first scan, Returned.boot gives the bothRun frame and budget.
   Use boot_front at that frame, retaining the explicit startup state,
   and banksAtBoot transported by first_mem for its TopBank. The empty
   history follows from length zero. The startup cost ≤ 4416150000
   and reserve_room place the success of step 3 within CYCLE_LIMIT.
   Thus any non-stopped driver contradicts the assumed missing output.

The Returned hypothesis includes agreement of the selected roots and
common queries along the early trace. The physical boot bounds alone
do not supply that agreement.
