# CERT.3.2.7.C closing-transition Lean audit

**Verdict SOUND by source inspection at
`f17097834fd28dad350212b6d604771e8b326c95`.**
The declaration supplied at this revision is
`Alias29.U2752.LogCap.Price.closing_concrete` in
`SignLogCapMomentClosing2752`. The checklist's `hclosing`
is the consumer argument name in
`SignLogCapMomentTail2752.tail_concrete`.
The paper is [SignLogCapClosing2752.md](SignLogCapClosing2752.md).

`runBlocks_eq_at_reject` assumes that the evaluated signer prefix
at fuel t is unfinished and has PC `0x136c`. For any later fuel n,
the proof writes n as t plus d and uses
`split_compressions_unfinished` on precisely that prefix.
Its residual execution uses the same hash `extend D ∅ x.2`,
the same evaluated state `runState sub sk x t` and the same
image, since `sub.image .sign` reduces to `SignerLog.image`.
This keeps earlier compression charges on both sides.

`LogCap.reject LogCap.installed.exit` supplies the rejection
segment for that image and PC with compression allowance zero
and ordinary-step allowance three. `FixedSegment.sound` bounds
compressions of the residual execution at arbitrary fuel d,
including when d is less than three. The residual compression
count is therefore zero. Substitution into the evaluated split
gives the stated count equality for all n at least t.

`closing_concrete` takes the exact hypotheses demanded by
`tail_concrete`'s hclosing binder, at the same sample `(m,g)`
and with the same disjunction of inactive cut counts. The initial
class, strict cycle bound and that disjunction need not be used
after the unfinished-prefix and PC facts are given. In the
consumer, the closing branch obtains the PC and inactivity by
eliminating the ready alternatives, then applies hclosing at
the reached time. The other branches remain handled by the
consumer. This leaf supplies the closing equality and leaves
the rest of the tail estimate to its own premises.

Both the helper and adapter have `#print axioms` commands.
The proposed VM probe is `SignLogCapMomentClosing2752`.
This audit records no Lean run or axiom report.
