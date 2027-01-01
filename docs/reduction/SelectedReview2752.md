# Four selections with two trace lists

Independent review of 9.4.2.1.1–8 in ReaderUpperAcross2752 §§3–4
at ba6f06536. Source declarations use 54313f539. This checks the
success branch after constructing four ModelRun witnesses. The
upstream common search and exclusion of the failure tag remain
separate.

Use the scope of SignLogLowerReturnModel2752 with Payment open.
Here I is the common builder input and G the common successful heap.

~~~lean
theorem four_selected {x y : Paid} {l : Layer} {I : Inputs} {G : Heap}
    {b t c v : MachineState} {qs us rs : List Query}
    (place : x.p = y.p)
    (xb : ModelRun x l (input x l) x.h (baseAt x.p l) I (some G) (qs ++ rs) b)
    (xt : ModelRun x l (input x l) x.h (chosenAt x.p l) I (some G) (qs ++ rs) t)
    (yc : ModelRun y l (input y l) x.h (baseAt y.p l) I (some G) (us ++ rs) c)
    (yv : ModelRun y l (input y l) x.h (chosenAt y.p l) I (some G) (us ++ rs) v)
    (agree : ∀ q ∈ us ++ rs, y.h q = x.h q) :
    (result x l).2 = (result y l).2
~~~

By FinishAt at a some tag each result gives Won as its first
conjunct. Use Won.shared at SignLogLowerReturnEnd2752 line 52
on xb with itself at baseAt x.p l, and separately on yc with
itself at baseAt y.p l. Only one Picked from each application
is needed. Their pair lists may differ. For xt and yv use a
single joint application at x.p. It gives one list d, both
Picked proofs and SameCells at x.p. Rewrite x.p to y.p only
in the right Picked proof. Two separate self-comparisons would
not establish equality of the chosen lists.

For each base comparison the row argument of ModelRun.selected
is reflexive. The cursor depends only on the final coordinate
at ht2, additionally on the ht2 row at ht1, and additionally
on the ht1 row at ht0. These coordinates survive baseAt by
SignLogA5History2752 lines 130–133 and SignMenuRoute2752 lines
19–38. For each chosen comparison the cursor is reflexive.
The chosen row reads coordinate three, two or one respectively,
each retained by chosenAt. Thus the four applications preserve
the two lists exactly, including the common search suffix.

For each right Selected open prefixRun. Apply Issue.replay in
SignLogTraceReplay2752 line 117 once to the prefix and trace
together using agree. Keep the same length, cycle inequality,
back, hit and pathData. None of the latter fields depends on
the hash. To instantiate agree in the paper application split
membership in the append. Use the right builder permission on
us and the common search permission on rs. In each case reverse
the given off-frame equality at that permitted query. No
agreement on the left build prefix qs is needed for this step.

Apply selectedAcross in ReaderInstalledSelectedResult2752 line 46
with the two left selections and the replayed right selections.
Its descent uses the two trails and reflexivity of the shared
list. The remaining fields are SameCells.link at chosen index
j+1 with offset 16 for j below depth, lo at sibling index zero
and hi at that same sibling plus eight. They are the fields at
SignLogReturnReports2752 lines 29–39 on the original x.p.
This supplies exactly the common-address comparisons needed
after transporting the right selected path back along place.
