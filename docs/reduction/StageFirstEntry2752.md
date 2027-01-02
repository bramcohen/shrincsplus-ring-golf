# CERT.3.2.6.C — first entry from prefix replay

In SignLogCapMomentCylinder2752, post_setup_subcylinders
receives equality of executions only at the selected time in
hstop_entry. Endpoint equality alone does not imply equality
of first-entry times. For a Boolean entry test, take two
traces with states (false,false,true) and (false,true,true).
They agree at time 2, and their first entries are 2 and 1.
This is a counterexample to the generic inference, without
making an assertion about reachable installed signer states.

The cylinder proof already has the stronger information.
For a representative table g₁, set n to its entry time and
let S_pre contain the original cylinder and all the reads
through n. Any completion g₂ agreeing on S_pre agrees on every
readBefore through n. For each k ≤ n,
runAt_and_readBefore_eq_of_agree gives equality at k.
Thus the exact replacement for hstop_entry in the cylinder
lemma is

```lean
∀ g₁ g₂, Cyl S₀ v₀ g₁ → Cyl S₀ v₀ g₂ →
  (∀ k ≤ (tEntry g₁).val, runAt s sk (m,g₁) k = runAt s sk (m,g₂) k) →
  tEntry g₂ = tEntry g₁
```

Use the replay lemma at every k to feed this premise, then
at k = n to identify the transcript and preserve the entry
state as in the existing proof. Retain post_setup_subcylinders
with its current type as a wrapper. Its endpoint premise
consumes the new premise's equality at n.

For a firstAfter entry, take a fixed lower time a and assume
the representative actually hits P. Write m for its first
hit. If the two executions agree through m, the completion
hits at m as well, so its first hit m' is at most m. Its
actual hit at m' transfers back to the representative by
the same replay through m. Minimality then gives m ≤ m'.
This proves equality. A firstAfter fallback on an empty
hit set is outside this argument. The installed use must
supply a hit, or treat the appropriate capped stop separately.
If the lower time comes from a previous stage, establish its
equality in the earlier cylinder before applying this step.
