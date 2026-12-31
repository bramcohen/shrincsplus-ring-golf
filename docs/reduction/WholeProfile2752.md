# Measuring the three WB360 pilots

Start from the plain bundles at `4fd523b6f86c7a495f31254fd762e377de77f5c6`.
Insert `set_option profiler true` and `set_option profiler.threshold 100`
after the imports and before the first section. Keep the members, order,
axiom probes and driver identical. Use separate clean jobs with one target
each and retain full stderr as well as CPU, wall and peak RSS.

For each module take K and E from the cumulative type checking and
elaboration categories. Do not sum individual output, which omits events
under 100 ms. In Lean 4.33.1 Lean/AddDecl.lean times the declaration
addition path. K is a proxy for checking work in this build, not a
measurement of the comparator. E describes the elaboration category
only. Report K/(K+E) separately from K divided by measured body time.
Do not count all remaining time as elaboration.

Use plain and instrumented runs to flag perturbation. Treat the pilots as
three selected scenarios. A closure estimate needs matching categories,
with standalone heavy certificates and unmeasured modules separate.
Do not multiply a startup charge by a kernel fraction or extrapolate an
ordinary bundle to a certificate without an explicit sensitivity assumption.
