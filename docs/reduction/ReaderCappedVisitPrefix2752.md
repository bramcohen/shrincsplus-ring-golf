# Replay an active capped prefix through failed paid visits

Use a prefix witness indexed by the actual capped counters (i,j)
and the failure history. Its initial state is ((0,0,[])).
A skip advances (i) and keeps (j) and the history. It certifies
the current scan is active and the physical selector returns none.
A failed paid visit certifies activity, the selected place, and
the failed stage. It advances both counters and prepends that
place and stage. It also retains the existing blocked-address
evidence for each address excluded by that failure.

At each active step, the loaded-message salt identity rewrites
the capped driver to the physical selector and the actual visit
evaluation at the indexed salt. Therefore the stopped indicator
at the start equals the stopped indicator at the end of the
prefix. Induct on the prefix using the skip and retry equations
of `stopped_of_active`. A selected successful visit at the
active endpoint makes the indicator zero, so the capped model
issues. That is the model-issuance premise of the existing
capped winner readback.

The same induction carries `BankHistory.Past` using its skip
and fail constructors. In particular every earlier raw digest
pick is blocked in the required sense. The first-selected
win theorem now applies after an explicit prefix which may
contain failed paid visits. The witness must supply each actual
failure and its blocked-address evidence; the proof does not
infer them solely from a later clear measured row.
