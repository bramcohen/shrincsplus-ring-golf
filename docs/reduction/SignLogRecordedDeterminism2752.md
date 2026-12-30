# A single successful prefix determines the installed prefix

Fix z, h, tag and a visit program V as in CapIssue.Recorded.Trace.
No restriction on how V uses salt or digest is needed. Write

```lean
Won z h tag V i j fs p :=
  Trace z h tag V i j fs ∧
  selectPhys tag fs (answer z h i) = some p ∧
  evalWithAnswerFn h (V (saltAt z h i) (answer z h i) p) = Sum.inr ()
```

## Determinism

For any two traces at the same i prove

```lean
Trace z h tag V i j fs → Trace z h tag V i k gs → j = k ∧ fs = gs
```

Induct on the first trace and invert the second. At zero both are
start. In each successor case apply the induction hypothesis to
the predecessors and identify their payment counts and histories.
Skipping on just one side would make the same selection both none
and some. Two skips preserve the data. With two retries inject
some to identify the places, then inject Sum.inl on the same visit
evaluation to identify the failing stages. The prepended entries
and incremented payment counts thus agree.

Next prove

```lean
Won z h tag V i j fs p → Trace z h tag V u k gs → u ≤ i
```

Induct on the second trace. Zero is immediate. At a successor v+1,
the induction hypothesis gives v ≤ i. Strict inequality suffices.
For equality, use determinism at v to identify the predecessor with
the winning trace. A skip contradicts the winning selection. A retry
has that same selected place, so its failure contradicts success.

Consequently, given Won at i,j,fs,p and at u,k,gs,q the two bounds
give i = u. Determinism gives j = k and fs = gs. The selections give
p = q. Any two attached Ledger lists now coincide by Ledger.unique
on that common trace.

## Supplying the reader

In VerifierRelease, let z = tailEntry sk m, V = visit sk m and
tag = mark roots. The specialization InstalledPrefix.ofWon takes

```lean
(top : evalWithAnswerFn h (root scanFull sk) = some roots)
(win : Won z h tag V i j fs p)
(on : K p = true)
(safe : (∀ q, K q = true → ¬ excluded fs q) ∨ LocalSuccess sk m z h tag i K)
(cells : Agrees z h tag m i K D r H)
```

and proves InstalledPrefix sk m h D r H. In its universal test,
the top equality identifies the roots, and the test trace, selection
and success form a second Won. Identify all indices and use exactly
the given K, on, safe and cells. No activity hypothesis on the supplied
prefix is required. This implication does not assert that a successful
trace exists when InstalledPrefix holds. Its universal test could have
no instances. A successful installed signing return supplies an instance
by receiptOfResult.
