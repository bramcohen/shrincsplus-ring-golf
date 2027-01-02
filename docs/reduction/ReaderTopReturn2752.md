# Identify a returned tree witness with the selected pair

W21.165 on 5b689e61b follows ReaderUpperAcross2752 §7 with the target

~~~lean
theorem selectedTop (x : Paid) {a : Tree × Tree}
    (got : evalWithAnswerFn x.h (fullPass (inputLeaves x.h x.sk)) = some a) :
    ∃ t, LogCap.BootProof.Returned x.sk x.m x.h x.roots t ∧ atPair t a
~~~

Use signer_seek.arrival and walkTrees with top_path. Compose both
paths. Induct on LivePath to obtain a Prefix at returnedPC, prepending
each ordinary or hash step because the source pc differs from 0x1010.
At common fuel n+k apply Prefix.finish here and to the returnedPC
prefix of dualTrace applied to pricedReturn. The lengths coincide by
congrArg Prod.snd, so the composed path satisfies the required bound.
TreeExit.trees gives atPair from got. Exit.success with x.top supplies
the remaining fields. Apply top_of_front and Returned.of_top_back,
rewriting calls_root on the trace. This supplies its own returned
witness without identifying its machine state with x.tree.
