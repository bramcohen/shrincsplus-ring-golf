# Grouped charges at a fixed block (6.2.2.13)

Use the physical order and named lists of JointPhysicalLists,
with card D = forced M. Write A(u,t,y,z) for the folded atom
at assigned dates u, target t, helper ranks y and words z.
Let H be a finite history type. A rational charge W h u t y z
may be signed. Require a nonnegative common payoff F and for
each u,t,y,z the inequality

    ∑ h, W h u t y z ≤ cutTest M.after F (A(u,t,y,z)).

Then the sum of the history charges, averaged over t,y,z and
summed over u, times n*(16*n)^(forced M+c+m) is at most the
sum of F over the actual trimmed table list. This follows from
finite interchange, monotonicity, and actualPositions. In the
application the pointwise premise can instead be checked per
decoded profile as follows.

Let code map each h to its center pattern, and g be runCode
at u,z. Charge W only on code h = g. If each fibre over g
pays at most one, summing W against the common nonnegative
payoff satisfies the premise. The fibre weight can depend on
the digits and the words. Injective unit charges are a special
case by profileCharge. For the actual dates, actualBirth and
readAll give exactly the profile test, hence keeping every
active-day bit costs the indicator product of vectorTest.
The mask payoff must vanish beyond the survivor cut, or be
restricted to that cut explicitly. This bound leaves the
per-fibre payment obligation visible.
