# Full fresh price on live transcript fibers (RL-02)

Fix the message, iteration i and level j. Write
E_c(h) := (τ h = c ∧ t.live i h = some j).
The target is the last field of StageLaws, which is the fresh
premise of Uniform2752CertificatePrice.price_of_sheet:

    part p t i j .fresh ≤ p.gain 2 * t.inner i j 2
      + weight t i j * p.loss 2 j.

Assume the following on each nonempty E_c.

* E_c is invariant in both directions under updates at q₀ c.
* The accumulated fee at i on E_c is b₀ c.
* The width bound uses E_c on the selector side. For every width w,
  the expectation of the next quote on E_c with kind = fresh and
  width w is at most R^(b₀ c) * u * (s_aff * z w + u_aff) times the
  mass of E_c with physical selector result fresh w.

Use the same nonnegativity, width normalization and sheet inequality
as fresh_of_fibers. Classify a table as some (τ h) when t.live i h =
some j and as none otherwise. A live class can only be some c, on
which classifier equality is exactly E_c. Define the unused
none-indexed data by choosing the original class of the zero table.

In fresh_of_fibers, the only use of hinv c is inside the nonempty
live branch at fiber_fresh_le. In the empty live branch both the
quote and fee integrands are zero. Factor the existing theorem
into a core with hinv guarded by existence of a live table in the
class and a wrapper preserving the original signature. The option
classifier meets hconst by construction. Its guarded hinv, fee
and width premises reduce to the three assumptions. The guarded
none cases are impossible.

Equivalently, apply fiber_fresh_le to the indicator class E_c. It
bounds the selector mass at w by the mass of E_c multiplied by
acceptance and the strict weight for w. Multiply by the nonnegative
width coefficient, sum in w, and use width_affine_mean. The input
fee mass is R^(b₀ c) times the mass of E_c. Sum the class bounds to
obtain weight t i j times the affine sheet factor. Apply the sheet
inequality to conclude.

The live restriction matters. Consider a uniform Boolean word, a
constant τ, and a live predicate and selector event both given by
the word being true. The joint live-and-selector mass is 1/2,
whereas the product of their marginal masses is 1/4. The transcript
class is stable, but the restricted class is not.

## Installed dependencies

At bundle e ba5397738, hfresh_w_concrete prices one transcript and
width and assumes hclass, hstop and all four concrete stage
inequalities. Its selector-side event has transcript equality and
physical selector result without an explicit live filter. It gives
the restricted inequality if one live table makes every table with
that transcript live, or if the stage construction proves the
inequality directly with the restricted class on both sides. The
unrestricted inequality does not justify restricting only its
right-hand side.

SignLogCapMomentUnread2752.hunread_of_gaps supplies live unreadness
conditional on EntryGap and StepGap. The installed proof still
needs live-class transport, a common scan coordinate, and the fee
identification. The cost inequalities need the post-setup cylinder
partition, domination of good success by the ordered tapes, and
the bad/failure mass bounds. Carbon-1 at 4b39d013d supplies the
joint-product paper route and arithmetic checks, with no
hcouple_4stages Lean declaration. These obligations are upstream
of the fresh aggregation.
