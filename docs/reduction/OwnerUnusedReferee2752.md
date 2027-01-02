# CERT.3.2.6.C — referee report on unused quarter slots

Verdict SOUND for the scoped obstruction in OwnerStageUnusedSlots2752
at 6dbb9d3b56. Checked against owner_hcouple_concrete at b3a4551ff4.
The FreshConcrete change at a6f01fe36 fixes cost constancy rewrites
and does not supply a competing schedule or change hdom. This report
does not adjudicate a later implementation of a completed schedule.

Measured independently by running python3 -B on the witness script
in a temporary extraction of 6dbb9d3b56 with its SignLogFixedCover
helper, tools/rv-run.cpp and both image modules. The replay passed
the image digest checks, reported success after 547853695 steps and
1104091702 cycles, and found site 11 nonces 0,1,2 with three calls
at each degree. The script observes the two menu hash sites and
checks the degree split and common header. These are execution
measurements. They do not test a proposed physical Good0 predicate.

## Quantifier check

At fixed cylinder a and unread table z₀, g = mergeCyl ... z₀
is already determined before choosing ω₀ or spare. The antecedent
succ0 g ∧ Good0 g is therefore independent of both. The conclusion
requires Goodn for **every** initial array and spare. The exchange
requests depend on the past physical answers. Changing an untouched
initial target cannot alter the schedule, by induction over its
steps, and the target retains its original answer.

At a quarter tip the input list is finRange 5. In chooseInj its
Nodup and length tests hold on the unit oracle. Consequently the
child function at the parent join reads each corresponding target
by Fair.fill_at. Two identical words at different indices project
to identical nodes, violating the child's output distinctness at
that join. Recursive goodness propagates this failure to the root.
In particular setting both unvisited entries to zero suffices.
The spare cannot repair either value.

In fact **one** unused entry in such a tip is enough. If any entry
was assigned, take the value of that assigned entry in the final
array and initialize the unused entry to it. The assigned answer
is unchanged, since the schedule is unchanged and the assigned
answer came from the physical table. If none were assigned, use
any two positions. Thus a faithful observed-only schedule must fill
every position of every quarter tip on every successful point
included by its physical Good0.

## Decision

Reject the inference from observed-prefix goodness to this hdom.
The example does not refute an implication that excludes the
fixture, the numerical moment theorem, or the joint-product repair.
For the latter apply the ordinary price on the joint good region
and the hard price on its complement as in #599 and the interface
audit at dfb9d44ea6. For a deterministic completion prove the
additional unread capacity and bijection before using a physical
Good0. The common remaining obligation is the installed simulation
and work comparison through the stop.
