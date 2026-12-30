# Issued.Signing directly from the retained scan

Target in SignerLog.CapIssue, with the full HT3 root and a returned tree

    signingOfReturned {sk m h p tree}
      (ret : LogCap.BootProof.Returned sk m h p tree)
      (pair : evalWithAnswerFn h (Top.root Top.scanFull sk) = some p) :
      Issued.Signing sub wire h sk m (Issued.SplitSalt.ask m)
        (accepts h m (packetKey h p)) (2^25) 15.

The ready predicate at remaining nonce and payment counters n,k is

    ∃ fs, ScanKept (tailEntry sk m) tree h (mark p) fs (2^25-n) (15-k) s.

No global reachability hypothesis is required on that state. The launch
and paired search work for any such invariant. In particular we need
no inference from an arbitrary Arrived proof to a memory equality.

## Boot, query and skip

The exact first scan in initialKept is the evaluation of startup, with
scan and the mark arrays from the returned tree. Retain the endpoint
equality before weakening to ExitLink. The same boot supplies OwnerStartup
and Started. The startup is a selfRunUntil from the initial state, hence
stopped gives the prefix of Issued.Path. An active scan excludes each
zero-counter exit by its inequalities. The loaded message gives the
SplitSalt.ask equation by nonce_index. At the resulting query dispatch
the answer using the actual route. For an unselected or already marked
candidate, direct_exact or marked_exact from KeptSteps supplies the next
active scan, with the same payment counter. If inactive, guardPC goes
to rejectPath. The remaining branch has Paying and selectPhys at the
same state and therefore gives Paid with PaidKept.

## Payment

physicalLaunchGoal supplies ordinary steps from the payment endpoint
to the HT2 request. At each reached tree the evaluator treeRun is a
selfRunUntil, so stopped gives Arrived to its first projection. Likewise
for haltRun. Concatenation therefore reaches runPrefix for any failure
stage. This argument preserves actual states and makes no inference
from equality of exit codes.

Use launchVisitFrom on that very launch. On failure, reached_end gives
the exact pc, stack, retry frame and saved path. Request.index and
Request.paid advance the counters, Request.keep and extra preserve
Both and Carry with the returned counts. Compose the retained bank from
tree to old and from old to the failure state. Scan.write then updates
the history only in its band, disjoint from the two mark arrays.
After the last payment the slot test rejects. Otherwise resume and
take the guard. If active, after_write gives the new scan and
ScanKept.reenter supplies its bank. If inactive use rejectPath.
Both remaining counters have decreased by one.

On success all three lower tests passed. Apply Pass.transfer three
times, using lowerBodyBank at each reached entry, to get nextReady and
the model owner success at the end of the three tree runs. By
Launch.ownerSelected there is an Arrived extension to a SelectedAt
endpoint. Apply selected_path with the reflexive path from that endpoint.
This leads to HaltResult for the stored salt. Result.salt_eq and
suffix_of_salt supply Issue via output. Here 2^25-(i+1) = n follows
from i = 2^25-(n+1) and n < 2^25, so this salt is the one used in
the current query. Bind these paths into the two alternatives of
Issued.Loop.step and pair the loop with the startup path.

The counters here are the fifteen-slot issue counters. The lower
request still uses 26-(j+1) in its paid field, exactly as in Launch.
Only the physical guard uses fifteen.
