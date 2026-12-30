# From a successful halt to the exact scan prefix

In SignerLog.CapIssue.Recorded take the statement

    theorem selectedRun
        (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some roots)
        (run : Arrived (tailEntry sk m) h T) (halt : Issued.Halt im T) :
        Selection sk m h roots T

Use BootProof.topAgreement.returned for the actual tree. Write z for
tailEntry sk m, a i for answer z h i, r i for saltAt z h i, b for
Signer.TopTokens.mark roots and V for TargetStages.visit sk m.

Define Trace z h b V i j fs by three constructors. Initially both
counters are zero and fs is empty. A selectPhys b fs (a i) = none
increments only i. A selection of p with V (r i) (a i) p evaluating
to inl f increments both counters and prepends (p,f). The table h
is unchanged throughout this definition. The list therefore records
only paid failures. Trace keeps the exact ordering and distinguishes
a skip from a paid failure even if their raw visits would agree.

Selection means there are i, j, fs, p, tree, s, y satisfying

* Trace z h b V i j fs and ScanKept z tree h b fs i j s,
* Arrived z h s and selectPhys b fs (a i) = some p,
* V (r i) (a i) p evaluates at h to inr (),
* Arrived z h y and SelectedAt z h m (packetKey h roots) n y,
* HaltResult z h m (packetKey h roots) n T for n = 2^25−(i+1).

## Preserve the exact list

At dispatch keep the selection equality even on a skip. In the
direct case pick is none. In the marked case history already returned
the equality. The bank proofs direct_exact and marked_exact yield
the unchanged fs with the advanced scan counter. An inactive guard
returns the rejection PC and cannot be mistaken for an active scan.

On failure keep the exact updated list in refusalKept. The proof of
retryIssued already gives the stage f, failure PC, saved addresses,
memory frame, counts and bank at runPrefix. Scan.write constructs
Both ((p,f)::fs). Use restored_scan with precisely this list and
ScanKept.reenter with the bank after the write. The two inactive
branches are issued rejection paths. Forgetting the list recovers
the earlier existential KeptReady postcondition.

## Keep the physical callback

For each paying step build the original A5.Paid and PaidKept using
the current ScanKept. physicalLaunchGoal supplies the real launch.
The first component of launchVisitFrom gives Reached. Started.visit_eq
and Stages.compose_eval therefore identify the restricted V result
with the outcome of the launch program. This equality is required
on each paid branch. In the successful case keep the state and
SelectedAt returned by Launch.ownerSelected before applying selected_path.
The preceding three tree runs give Arrived at the owner entry.

## Induction on the remaining scan indices

In an Issued.Path with rejection allowed, one can bind an endpoint
continuation that also takes Arrived from the starting point to
the endpoint. Induct on the path. A next node gives reflexivity.
Prepend a steps or hash constructor to each arriving prefix in
its continuation. The three rejection constructors need no
continuation. This is an actual run prefix argument. Equality of
exit codes alone would not justify it.

Start at the returned startup scan with empty Trace and the arrival
proof used by signingOfReturned. Maintain Arrived z h s, ScanKept,
Trace and i + fuel = 2^25. The zero case contradicts Active. In the
successor case use Arrived.scan on dispatch and continue from that
endpoint. A skip applies the first constructor extension. A paid
failure uses the exact retry path and its arrival, then the second
extension. Both recurse on the predecessor fuel. For success chain
the arrival through launch and callback, then apply selected_path
and retain its HaltResult together with the current witnesses.

This gives an Issued.Path allowing rejection whose successful post is
Selection. Every such post implies Halt by its last conjunct. Thus
Arrived.halt_post extracts the same Selection at the given actual
halt T. No new premise about a supplied payment oracle, persistent
panel or bank is used. The result does not assert service payload
equality or agreement of two independent oracle tables.
