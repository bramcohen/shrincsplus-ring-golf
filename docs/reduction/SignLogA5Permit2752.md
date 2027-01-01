# A5 per-query permission through termination

Section 2 of SignLogInstalledGridA5Statements2752 at 08998e5983 is
true on traversal 2a90ec48e. Use SignLogHeadTrace2752 for TracePrefix
and SignLogTargetMatch2752 for Clean. Both refer to the same installed
image via selfRunUntil. In SignerLog.Scan.TargetStages.Retry.A5 use
the sheet's good, finished and the following statements.

```lean
theorem goodTrans : ∀ h C a s t u i j,
    good h C a s t i → good h C a t u j → good h C a s u (i+j)

theorem goodFinish : ∀ h C a s, finished h C a s →
    Clean h a (selfRunUntil image C CYCLE_LIMIT s)

theorem goodLoop {h : Hash} {C : MachineState → Prop} {a : Addr}
    (P : ℕ → MachineState → ℕ → Prop)
    (step : ∀ n s b, P n s b →
      Endpoint image C s ∨
      ∃ t e m, good h C a s t e ∧ m < n ∧ e ≤ b ∧ P m t (b-e))
    {n s b} (start : P n s b) (room : b ≤ CYCLE_LIMIT) :
    finished h C a s
```

For transitivity use Prefix.trans and TracePrefix.trans at the same
middle state. Membership of each occurrence in the concatenation
comes from one component. At an ordinary step take the empty list.
At a valid hash take exactly the singleton hashInput of the source,
checking permitted there. In both cases exclude the cut at the source.

For goodLoop strengthen the conclusion to an endpoint with actual
length at most b. Induct strongly on n generalizing state and budget.
An endpoint supplies the empty trace at length zero. Otherwise apply
the induction hypothesis at m with budget b-e. Prepend the segment
by goodTrans. The room inequality gives e + (b-e) = b. In particular
a rank decrease need not cost any fuel, and a rejected offer can use
a smaller offer count independently of its search length. P may
existentially package a phase and its ledger. All stages must use the
same cut, hash and address within one application.

At an endpoint, split residual fuel into zero and successor. The
zero case is pure. At positive fuel the cut returns immediately, or
the output ECALL has x5=1 and cannot enter the hash branch. Calls are
empty in all cases. Instantiate TracePrefix at CYCLE_LIMIT-e, cancel
the subtraction and remove the empty suffix. This gives the original
list and its permission, which is precisely Clean. This suffices for
the isolated runs in lowerBody and ownerBody. For Issue.clean_tree
choose the actual queryTrace as its own witness and use Clean for its
membership premise. Pure result wrappers add no calls by calls_bind
and calls_pure. This does not supply the local packet classifications,
the installed step witnesses, or the comparison to the retry run.

## Recovering the list from a step bound

The sheet asks for one TracePrefix per path. With SignLogCanonCalls2752
on the pinned traversal revision, the following equivalent form avoids
threading lists through loops. Fix h, C, a, s, t, e as in good.

```lean
theorem goodIff :
    good h C a s t e ↔
      Prefix image h C s t e ∧ Canon.Good image C h (permitted a) s e

theorem goodOfBound {b : ℕ} (path : Prefix image h C s t e) (room : e ≤ b)
    (allowed : Canon.Good image C h (permitted a) s b) :
    good h C a s t e
```

Write L and E for Canon.L and Canon.E at image, C and h. At residual
fuel zero the trace equality forces zs = L s e because the suffix
is pure. Conversely Prefix at zero implies E s e = t by projecting
the state. Canon.calls_split e s k now gives TracePrefix with L s e
after commuting k+e. Thus check permissions on the canonical list
alone. If permissions hold to b ≥ e, take the first projection of
Canon.good_of_split at e + (b-e). No bound on calls beyond b or
hypothesis about endpoint t is needed. In the reverse direction
permissions up to e alone cannot certify a longer run unless its
suffix is also controlled. This is why goodFinish retains Endpoint.

## Exact per-instruction criterion

For a proof by control-flow invariants it suffices to inspect hash
instructions at reached states. Define Issues C u as the conjunction
of ¬ C u, fetch image u = some (.base .ECALL), u.getReg .x5 = 0 and
hashArgumentsValid u = true. The endpoint is unnecessary here.

```lean
theorem goodAtIff (path : Prefix image h C s t e) :
    good h C a s t e ↔
      ∀ i < e, Issues C (Canon.E image C h s i) →
        permitted a (hashInput (Canon.E image C h s i))
```

At a single step use Canon.cases_of. Stuck and ordinary cases
have empty lists. In the issuing case the one-step list is exactly
the input followed by the empty list. In particular Issues at an
early cut would be too strong without the negative cut premise.
For necessity split e as i + (1 + (e-i-1)) and project the first
step of the suffix by good_of_split twice. For sufficiency induct
on e, dropping the final index to apply the induction hypothesis,
then append the single step from E s (e-1) by good_split. This
works even after repeated visits to an identical PC. Use goodIff
only at the outermost boundary so no intermediate Prefix proofs
are required.
