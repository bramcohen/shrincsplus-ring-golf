# Use the tight join for both heap descents

After [MeterJoin2752](MeterJoin2752.md) at 2c1b64093 use these
signatures in Alias29.U2752.Top.Mem.

~~~lean
theorem join_allowance : ∀ P, P < 412 → 2 ≤ P → joinSteps2 P ≤ joinSteps P

variable {im : Image} {b : Word} {T : Leaves} {P : Nat} {H : Heap}
theorem join_batch (c : HT3.Matched.Blocks im b) (hP : 2 ≤ P) (hP2 : P < 412)
    {s : MachineState} (h : JoinPre b T P H s) :
    SimRun im s (batchNode T P H) (joinSteps P)
      (fun u H' cost => JoinBatchOut b T P s u H' cost ∧ Completed H P H')
~~~

Let C be capacity P and N be the capacity of child 2P times one
plus the capacity of child 2P+1, i.e. N = L*(R+1).
The target table gives C ≤ N on [2,412). In order of the successive
upper endpoints 4,8,16,32,64,103,128,206,256,412 the pairs (C,L=R)
are (7183,1492), (1492,543), (543,263), (263,180), (180,144),
(144,140), (144,14), (140,13), (14,5), (13,5).
The smallest slack is 16. Consequently

    8*N + (21*C+74)*C ≤ (21*C+82)*N ≤ (28*C+74)*N,

since 7*C ≥ 8. The remaining terms in the two allowances agree.
Use a single bounded kernel check for the displayed theorem on
the actual definitions, including the two boundary frames.
Apply SimRun.conseq to join_batch2, forget the output block bound
and retain the output structure and Completed on the very same run.

Move join_batch next to join_batch2 and import that file at the
signer heap consumer. Keep the prerequisite layouts, frame and
entry facts available before the metered proof. The old use loop,
two entry runs, combine runs and unmetered join step are now
unneeded in this route. Retain use_finish for the metered join.
