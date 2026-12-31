# Mask evidence at the reached dispatch

Specialize ReaderMaskPlan2752 §§2–4 and NonceMaskAudit2752 on
26e15596c. Keep the same bank induction and terminal state as
BankHistory.maskBank. Its previous input, a universal implication out
of Blocked, loses the arrival at the old scan and the dispatch cost.
Use the following predicate instead, in BankHistory with the names
of Uniform2752NonceMaskOpening and R9aPaymentScan2752.

```lean
def DispatchCuts (w : Trial K) (m : Message) (pair : Node × Node)
    (z : Signature CappedWriter.size) (f : Failures) : Prop :=
  ∀ T, Arrived (tailEntry w.sk m) w.h T → Issued.Halt im T →
    ShrincsGolf.readOutput SignerLog.sub.sizes SignerLog.sub.layout .sign T = z →
    ∀ x : Paid, x.sk = w.sk → x.h = w.h → x.m = m → x.roots = pair →
      Arrived x.entry x.h x.old → TopBank x.old →
      ∀ n c, Steps im (reply x.old x.a) n c x.t → c ≤ 413 →
        Arrived x.entry x.h x.t → Arrived x.t x.h T →
        ∀ row t, FailedAt x row t → Arrived t x.h T →
          cutAt f x.p (failedStage row)
```

Here f at the tagged member t is F (T.key t.val.1.1), with T in
this expression denoting the tag family. The four cases of cutAt
are membership in f.top at p.2.2.2, f.suffix at p.2.2, f.branch
at p.2, or f.leaf at p, in order third, second, first, owner.
Set acceptedAt f to membership in Census.keep of these same sets.

At a payment keep n, c, the dispatch proof and its bound. The
constructed Paid record retains the scan, selection and paying
witness. Use Arrived.scan for the paying endpoint, then Arrived.peel
with the original run and halt for its continuation. On a failed
payment compose the paying endpoint arrival with FailedAt.1 and
peel again at the failure endpoint. Apply DispatchCuts at this T
with that very FailedAt, before unpacking it for continuation at
the next scan. No failed address can be inferred from a successful
receipt alone. Given addrEq, rewrite just the indicated projection
to obtain the corresponding exclusion disjunct for the candidate
place. This contradicts the filter test of Census.keep. Thus
mask_failure and Past.retry apply. Keep Past.skip unchanged.

At the actual successful kept output require the four negative
membership facts at its place. These are the successful path's
ancestor and owner status obligations. Together they prove the filter
test, hence the true bit consumed by Past.winner via selectedPlace.
No implication from a true bit to an active cache is used. The
mask identity is with the tag's Census.keep only. Neither the
failure membership inputs nor successful path facts follow from
the filter lemma. Both remain physical obligations, scoped to the
actual reached sign with its output, before catalog projection.
