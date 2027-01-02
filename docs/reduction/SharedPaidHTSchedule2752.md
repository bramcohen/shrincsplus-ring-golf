# Last-level HT exclusion on the canonical shared schedule

At a live shared cut the physical prefix window gives a witness for the
existential in `prefTime`. The existential's `Nat.find_spec` gives `hitAt`
at the exact prefix endpoint. Its successful stop alternative is the
expected stratum `StageEnd`. Any cut or closed alternative is an
immediate `StopC` at stage zero. The conversion of the cut to `readyC`
uses `readyC_iff`, which transports the two cut predicates across the
seed agreement. If the time is already outside `openC`, stopping is
immediate regardless of which physical stop was found.

For `n > 0` with all earlier stages passed, the earlier reached-pass
witness supplies the physical request required for `last_shared_ht_no_ready`.
For `n = 0`, split on the exact prefix endpoint. A `StageEnd` supplies
its first-request premise. If the endpoint is already a `StopC` then
`firstAfter` equals that same time: the lower bound is the starting
time, which is itself a witness, and `Nat.find_min'` gives the upper
bound. The prefix-window exclusion therefore applies directly at
`e(1) = e(0)`. There is no premise on the final stage's pass or fail
label, so the result provides the unchanged-Ready exclusion on the HT
part of the installed reached-stage contract, for every `n < s.val`.
