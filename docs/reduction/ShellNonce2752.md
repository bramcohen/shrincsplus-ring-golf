# Installed nonce and verifier within 145000 new bytes

Use the issued route in NonceSplice2752 at 90e738c01. The first-shot
selector branch is a separate experiment. In particular its agreement
theorem cannot justify the selector-none premise of issue_advance.
Keep the readout proof in [ShellInstalled](ShellInstalled2752.md)
generic in the rows. Instantiate it on the direct rows.

## Local boundary

In SignedRow with the variables of NoncePoolReadout, specialize rows
to sourceRows source hb. Set inside to PopulationScope.trials a Q.
The only handoff needed after the nonce count is the following
predicate at an already fixed back table. No new witness type is needed.

```lean
def AtDraw (inside : trialSites a Q ⊆ D) : Prop :=
  let B := installedDraw rows Q sites back
  let tr := runTrial rows Q sites back inside
  ReaderAllowance.Inputs B.usable (drawStars B) (drawMids B)
    (fun o i j => (tr (o,i,j)).I)
```

Choose b and u once by poolReadout in the grid proof. Instantiate
AtDraw with back equal to b. Use that same u in the proof, in the
source and destination rewrites and in the score transfer. AtDraw
for an independently chosen b is useless here. In the section of
NoncePoolReadout, back must be included as a section variable in
the body. Export only the specialization after discharge of all
physical inputs. Do not add a hypothesis claiming AtDraw itself.

Apply ReaderAllowance.inputs with unusableMass on the direct rows
and k the sum of the projected places computed from u.index. The two
inequalities needed are exactly the conclusion of measuredPopulation.
Use the lower runPopulation proof of NonceSplice to obtain them.
Calling measuredPopulation as a black box would demand PriorEvidence
and a basewise release which the direct route need not have. The
first projection gives hI_pop. The second gives hKb with Kc equal
to ReaderAllowance.count, including the unusable correction once
per exterior after summing both halves. This replaces the auxiliary
count only. It does not identify actual place counts pointwise.

## Proof boundaries

* Fix the menu before expansion, retaining the extra recorded and
  normalized quarter predicates. Keep the held scan disjunct in both
  keep and fixed. Derive scanAt on those rows. Retain the original
  member-specific release. Build CacheEvidence at u.index directly.
  Equal bases give secret and coins, not member-specific release.
* In runGrid use issue_advance only at a reached active sign. Its
  supply is the actual opening equality and the bind-pack equality
  at the same issuedKey. Obtain them together by the catalog and
  the retained receipt. Keep both actual traces for a shared key.
  Use one indexed word comparison for each field family, then
  ProducedAgreement and sameBytes. No equality of unrestricted heaps
  or unsuccessful callbacks is used.
* Obtain LocalFacts only on the marked pair. Use agree twice, with
  reversed base and hash equations for the reverse direction. At an
  actual first visit establish inactivity by unkept and trialKept
  before invoking InactiveRanks. If unusable, trialOff contradicts
  the visit. This rules out an unattended existential choice of a
  successful witness for an arbitrary active array.
* For each usable triple fix the verifier list and answer before
  testing event. Use release_pair once with Fail equal to the same
  I-or-L predicate as in descent, E the marker, and off giving the
  empty list on failure. Its supply includes the actual Machine and
  Installed proof under keep, no generation, no bad input, agreement,
  no failure and no marker. Take both projections. A witness selected
  after observing the event would reverse the quantifier order.
* Use hL_pop_of_preExchange on the pre-exchange carrier, with N = Q-6.
  Supply hUs, hL_off, hcov, hnt and hpair there. The ordered time pair
  covers all inversion cases. Do not substitute the final column
  permutation into the adaptive tape argument.

## Raw addition limits

| Rows | Original B | Ceiling B |
|---|---:|---:|
| 5 and 5.1, shared population and direct cache | 109968 | 31000 |
| 5.2–3, restricted launch and marked facts | 32016 | 21000 |
| 5.4–6, repeats, service and active writer | 18179 | 14000 |
| 5.7, issued comparison and field equality | 74059 | 41000 |
| 5.8, verifier and paired release | 39604 | 26000 |
| 5.9, linked tape costs | 14848 | 12000 |
| Total | 288674 | 145000 |

The 53824 forecast for 5.1.2.6 overlaps the work of 4.6. Use only the
4.6 producer, keeping its injection and overlay costs there. Likewise
the tag law comes from 4.1. The comparison primitives shared with
section 9 must be charged once there. Include the actual applications
in the ceilings above. No saving is booked until all these inputs,
including the missing comparison witnesses, are implemented and checked.
