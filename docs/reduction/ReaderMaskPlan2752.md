# Digest retention versus cache activity

This corrects the last paragraph of ReaderPricedReplay2752 §5.
Its decode_place theorem gives the **mask**, not menu.active.
Use Census.keep f.leaf f.branch f.suffix f.top for the mask.
On physical rows cache activity also requires the examined
variable lists to be Nodup. A true isolated success bit, three
clear higher addresses and a list [z,z] give retention but no
activity. This counterexample is to the implication from the
bits alone. No claim of a concrete machine collision is needed.
The inactive-success branch is included in PhysicalMenu §2.2.

## 1. A plan from failure addresses alone

Use ReaderWriterMiss2752 in its namespace before namespace Plan.
The following construction removes the requirement to produce
a successful Witness for *every* mask-retained place.

```lean
def maskPlan (mark : Mark) (word : ℕ → BitVec 256)
    (mask : Place → Bool) : Plan where
  mark := mark
  word := word
  retained := mask
  failed i f := ∀ p, pick mark (word i) = some p →
    ∀ v, addrEq f v p → mask v = false
  excludes _ p _ h fail := fail p h

theorem mask_failure {mark : Mark} {word : ℕ → BitVec 256}
    {mask : Place → Bool} {i : ℕ} {f : Stage} {p : Place}
    (hit : pick mark (word i) = some p)
    (off : ∀ v, addrEq f v p → mask v = false) :
    (maskPlan mark word mask).failed i f := by
  intro q eq
  have same : q = p := Option.some.inj (eq.symm.trans hit)
  subst q
  exact off
```

This failed field is a certificate supplied at the actual
failure branch. It need not characterize a failure of an
unexecuted call. In particular if pick is none the proposition
is vacuous. Past.retry requires selectPhys some, and Past.skip
uses a stored witness with a pick equation. Neither can use
the vacuous case to exclude a real address.

## 2. Install the two predicates

Give Signing an additional place predicate accepted, fixed on
the tag by the four normalized status sets. In digest substitute
held r.accepted for held d.active. Keep the routed table guard
at active. A retained inactive ticket can thus open with no
payload. It is still observed in the charged process, but adds
no release by ReaderVisibleGrants2752. The decoder equality
in ReaderPricedReplay §5 now uses this accepted field. It is
not necessary to filter the sampled options again by Nodup.
In the physical Trial keep w.kept = d.active. Require
w.kept p → r.accepted p at a relevant place. For activity
defined by the isolated successful path and its Nodup guard
this follows by retaining the enabled ancestor tests and the
owner bit and dropping Nodup. With an actual issued receipt
the implication also follows directly from UpperLaw §4.2.
The latter suffices if one specializes the live implication
of PreparedB to its final selected index.

In InstalledAt keep height, token, top and boot. Replace live
by the preceding inclusion and the address fact in §3 on
the actual scan. In cells replace held w.kept by held accepted.
Take plan to be maskPlan with the physical mark and word array
and mask = held accepted. For PreparedB use the original scan,
arrival and words. The new cells are its scan.cell by reduction.
Given the kept readPlace and a pick equation, apply read_pick
to transfer kept to the picked p, then inclusion to get
plan.retained p. The proof of Signing.Match.cells uses the
same message_eq and frame and rewrites the accepted test only.
No change to the salt line, signature format or sign equation
is involved.

## 3. Payments and old skips

Use PaymentsB at the actual terminal T as in preparedB. For the
purpose of this lemma assume the successful program output and
its terminal buffer, as in fieldsOfOutput. Alternatively use
one T from from_result throughout, replacing the universal T
binder of PreparedB with that fixed T in the local replyB proof.
Form x at the given paying step with the same selector and bank.
The failure alternative of paidSplit supplies FailedAt x row v
and the failed stage. Retain the physical failure derivation
before projection in launchSplit. The following implication
is the local input needed here.

    On this reached paid failure, the address of x.p at
    failedStage row belongs to the corresponding set of f.

Use the common supplied start, Arrived to the scan, the actual
payment segment and the continuation to the given halt. The
failure is therefore on a completed visit of this same sign.
For an upper failure, by UpperLaw §§3–4 the successful higher
records force the enabled input. The completed zero witnesses
membership in the zero set at this address on the current whole
block. For an owner failure use the three successful higher
records and their last target. The physical invocation agrees
with the isolated computation by the normalized owner replay
of §4.2 there, including a completed zero. This is precisely
the owner failure bit. This invocation of the physical row
comparison is a premise on completed visits, including failures,
and cannot be derived from a lemma restricted to successful
offers alone.

Take hit = (selectPhys_some sel).1. For v with addrEq at the
failed stage, the equal address is respectively v.2.2.2,
v.2.2, v.2 or v at third, second, first or owner. Substitute
in the membership above. One disjunct of the exclusion in
Census.keep holds, hence held accepted v = false. Apply
mask_failure. This gives the last field of the failure branch
of PaymentsB. Past.retry records this witness and Past.skip
propagates the address exclusion to every skipped later hit.
An ordinary rejected word has pick none. Thus Past.winner sees
the actual mask decoder cells, even at duplicate successes.

## 4. Final offer

At the successful branch take the same output and kept proof
as in panelOfActive. Use fieldsOfOutput on this output. That
proof ignores the retained premise on its arbitrary callback.
It gets the salt from from_offer at the common halt and
identifies issuedKey by b.frame. This uses only the word and
scan.answer projections of the plan, definitionally unchanged
by maskPlan. Hence no additional table coverage at an inactive
place is required, even if FieldsAtReturn retains its binder.
At the actual winning index use the kept hypothesis of replyB,
read_pick and the inclusion in §2. Apply Past.winner with this
mask-retention proof and then use the actual output record.
The remainder of replyB is unchanged. This proves the reached
sign equality on a successful active output only. The first
inactive successful output is still handled by the nonce
charge. No new loss term arises.
