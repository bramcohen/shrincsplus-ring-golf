# CERT.3.2.7.C closing transition source audit

**SOUND** at `f17097834fd28dad350212b6d604771e8b326c95`.
The exact module is `SignLogCapMomentClosing2752` and its theorem is
`Alias29.U2752.LogCap.Price.closing_concrete`. The checklist's
`SignLogCapClosing2752.hclosing` names the paper and the consumer binder.

For every finite query domain D, key, message, cut i, level j and entry
predicate r0, the theorem supplies the `hclosing` argument of
`SignLogCapMomentTail2752.tail_concrete`. The binder matches at
`b8c7e4d29be28411c27c6d51d0a430760724c97e`, including the two
alternatives for inactivity. With r0 g, t below the cycle limit, the
prefix unfinished at t, the run state at PC 0x136c and either inactivity
alternative, it proves equality of the compression counts at n and t
for all n ≥ t.

The helper `runBlocks_eq_at_reject` proves the equality using only the
unfinished prefix, the PC and the fuel order. Writing n = t + d,
`split_compressions_unfinished` expresses the charge at n as the
charge at t plus the charge of the continuation from that evaluated
state. The prefix and suffix use the same `extend D ∅ x.2` oracle and
the same signing image. `LogCap.installed.exit` supplies the code
window for that image. At 0x136c, `LogCap.reject` takes two ordinary
instructions, sets the halt selector and the failure status, then
executes a terminal ECALL. Its fixed segment has zero compressions
and false continuation. Thus `FixedSegment.sound` at fuel d bounds
the suffix compression count by zero, including when d is smaller
than the number of instructions in the suffix. The natural count is
zero and the split reduces to equality.

The trace consumer establishes the unfinished status and extracts the
PC and inactivity disjunction before calling `hclosing`. The closing
lemma consequently does not require a ready cut to exist. It charges
all blocks accrued before rejection and freezes the charge from that
point onward. The source statements use the same run count and state
definitions on both sides of the handoff.

The sole recorded premise is `CERT.3.2.1`. The closing proof does not
consume its continuation or rate inequalities. It uses the installed
exit-window certificate, the rejection segment, and the general
evaluation split and fixed-segment soundness theorems. If the
checklist premise list is intended to give the open inputs of this
lemma, the list is empty. The actual call of `closing_concrete`
belongs in the assembly of `CERT.3.2.7.0`.

Census 7.8.6. Source inspection only. No VM job or axiom result was
verified here. Certified value and Lean source deltas are zero, and
build-time delta is unmeasured.
