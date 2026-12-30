# Recover the recorded scan from returned bytes

Strengthen CapIssue.Recorded.selectedRun to

    theorem selectedOfResult {buf : Bytes 2752}
        (out : evalWithAnswerFn h (machinePrograms sub .sign (sk,m)) = some buf) :
        ∃ roots tree T,
          evalWithAnswerFn h (Top.root Top.scanFull sk) = some roots ∧
          BootProof.Returned sk m h roots tree ∧
          Arrived (tailEntry sk m) h T ∧ Issued.Halt im T ∧
          readOutput sub.sizes sub.layout .sign T = buf ∧
          SelectionAt sk m h roots tree T

Unfold machinePrograms and evaluate the map. The output of sub.run
is present and the bounded execution therefore exits successfully.
Take T to be its final state. To obtain Arrived, use path_of_success,
then induct on the nonrejecting path to obtain an endpoint v with
Arrived and Halt. Each steps or hash node prepends the corresponding
constructor. A rejection is impossible. Apply Path.sound to this
arrival with postcondition equality to v and the original execution
fuel. This proves T = v. The submission's output equation identifies
the exact bytes read at T. This is the endpoint argument used in
ReaderWriterScan2752.evaluated and ReaderWriterReceipt2752.from_result.

Split on the top evaluation. If there is no pair, BootProof.outerMiss
gives a reached state at 0x1010 with x10 equal to zero. The miss
theorem supplies a rejection path there with false postcondition.
Prepend its arrival with Arrived.continueWith and use Arrived.halt_post
on the successful halt to derive false. If there is a pair, apply
selectedRun to obtain the returned tree and the full scan evidence
at T. In particular the scan index, selected callback and paid indices
in SelectionAt.writer refer to precisely this sign result.

No key-generation output, assumed top success or separate physical
payment supplier is needed. An Arrived prefix alone would not suffice
to identify the returned bytes. The output hypothesis ensures the
actual execution was successful within its fuel.
