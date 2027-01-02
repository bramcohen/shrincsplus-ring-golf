# Keep the ideal Owner auxiliary table in the reached price split

`CERT.3.2.7.0.u8` needs the Owner moment on a reached observation
fiber. The existing `owner_joint_cylinder_le` prices a predicate
`GoodJoint : (D → Ans) × OwnerAux w → Prop`. The older
`SharedOwnerFiberInputs` interface on Cedar's
`cedar-shared-owner-fibers` branch instead asks for
`Good : (D → Ans) → Prop`. The projection from a joint good event to
a physical good event is not automatic.

## A small counterexample to the projection

Let the physical space `X` have one point, let the ideal auxiliary
space `Y` have two equiprobable points, let the reached event and the
pass event always hold, and let the block cost be zero. Define
`GoodJoint(x,y)` to hold at exactly one of the two auxiliary points.
The joint ordinary moment is `1/2`, and the joint bad mass is `1/2`.
Thus bounds with ordinary coefficient `1/2` and bad coefficient
`1/2` both hold. Any physical `Good(x)` is either true or false. If
true, its ordinary moment is `1 > 1/2`; if false, its bad mass is
`1 > 1/2`. No physical `Good` satisfies both bounds. This remains
true even though the physical pass is certain and the hard cap is
zero. A deterministic physical good predicate requires an additional
all-auxiliaries or selection theorem, which the ordinal coupling does
not provide.

## Joint fiber interface

On a fixed width `w`, physical reached event `E`, physical Owner pass
`P`, and physical block cost `K`, retain
`G : X × OwnerAux w → Prop`. Require these four facts:

```text
(H)  E(x) ⇒ K(x) ≤ widthBlocks(widthIndex w) + 1250000,
(O)  E_{(x,y)}[1_E(x) 1_P(x) 1_G(x,y) R^K(x)]
       ≤ zWidth(w) · multiplier(0)/10^10 · Pr_X(E),
(B)  Pr_{(x,y)}[E(x) ∧ P(x) ∧ ¬G(x,y)]
       ≤ stageBadQ(0) · Pr_X(E),
(F)  Pr_{(x,y)}[E(x) ∧ ¬P(x)]
       ≤ stageFailQ(0) · Pr_X(E).
```

`owner_joint_cylinder_le` provides (O) from a single reached
coordinate cylinder, the ordinal request selector, and its
good-domain physical cost comparison. `owner_hard_pow_le` turns (H)
into `R^K ≤ zWidth(w) · priceQ(1250000)`. The bad and failure
probabilities are *joint* for a uniform application of
`stage_joint_succ_fail_split`; (F) is equivalent to the physical
failure probability by `ex_fst` because its indicator ignores `y`.

The exact transfer from the unread-table expectation of
`owner_joint_cylinder_le` to (O) uses
`expect_joint_cylinder_le` with index type `Unit`. Take the sole
site set `S`, its observed values `v`, and the partition
`E(g) ↔ ∃ _ : Unit, Cyl S v g`, obtained from the reached-cylinder
identity. The disjointness premise is trivial for `Unit`. Use the
local integrand
`F(g,y) = if P(g) ∧ G(g,y) then R^K(g) else 0` and the
constant bound
`zWidth(w) · multiplier(0)/10^10`. The coupling supplies the
local bound after `mergeCyl`; the `Unit` sum reduces to the
constant times `Pr(E)`. This transfer requires no claim that the
auxiliary tape's good event is physical-only.

Apply `stage_joint_succ_fail_split` with terminal values `(1,0)`.
The left side simplifies by `ex_fst` to the physical weighted pass
moment. Its coefficient is

```text
zWidth(w) · (multiplier(0)/10^10
             + priceQ(1250000) · stageBadQ(0))
  = zWidth(w) · ownerCoeffA0Q.
```

Apply it again with `(0,1)`. Its left side is the physical weighted
failure moment and its coefficient is

```text
zWidth(w) · priceQ(1250000) · stageFailQ(0)
  = zWidth(w) · ownerCoeffF0Q.
```

These are the exact two conclusions of `shared_owner_price_at_width`
without fabricating a physical `Good` predicate. The existing
`shared_owner_fiber_prices` width summation can then be reused after
replacing its local input by this joint theorem. If width is fixed by
the observed context and matched selected place, the summation is
unnecessary. If width varies, its subfibers must be handled by a
disjoint cylinder refinement before applying the ordinal coupling;
the numerical sum alone does not make a subfiber a cylinder.

The width sum must quantify over a **dependent auxiliary type**:
at width `w` the ideal space is `OwnerAux w`. A theorem taking a
single fixed type `Y` for every width is a valid abstract inequality,
but cannot directly consume the installed Owner coupling, whose
site and tape types change with `w`. State the sum input as
`∀ w, SharedOwnerJointFiberInputs w (E ∧ width = w) P K
(Y := OwnerAux w)`. Inside the width sum, instantiate the
one-width joint theorem separately with `Y = OwnerAux w`; its
physical conclusion no longer mentions `Y`, so the ordinary width
partition then proceeds unchanged.

## Lean shape

Define `SharedOwnerJointFiberInputs w E P K` with an existential
`GoodJoint : X × OwnerAux w → Prop` and the four facts (H)-(F) above.
Prove `shared_owner_joint_price_at_width` by two applications of
`stage_joint_succ_fail_split`; the proof of
`hstage0_of_joint_coupling` in `SignLogCapMomentCoupling2752` gives
the exact ring identities and `ex_fst` rewrites. Prove a replacement
`shared_owner_joint_fiber_prices` by the width partition argument
already in `SignLogCapMomentSharedOwnerPrice2752`.

The replacement changes only the *conditional input type*. It does
not prove the physical (H), (B), or (F), nor the request selector and
good-domain comparison needed for (O). Those are the remaining
installed Owner obligations on the reached fibers.

## Defect union on the same joint space

The existing numeric lemmas `hbad_of_four_defects` and
`hfail_01_of_five_defects` are polymorphic in the finite sample type.
Instantiate that type with `X × OwnerAux w`, the event with
`E'(x,y) := E(x)`, the pass with `P'(x,y) := P(x)`, and good with
`G(x,y)`. For bad mass, cover `E' ∧ P' ∧ ¬G` by loss, bucket,
veto, or miss. For failure, cover `E' ∧ ¬P'` by loss, bucket,
veto, new-offer miss, or the extra shortage-and-miss event. The
five probability inputs are conditional on the **same** joint
cylinder as the ordinary price.

The two union lemmas give the required joint (B) and (F), because
`Pr_{X×OwnerAux w}(E') = Pr_X(E)` by `ex_fst`. This is a direct
route from the installed event decomposition to the joint price
interface. The probabilistic bound for the extra Owner failure term
is `stageBadQ(0)/8192`; marginal bounds of
`Pr(shortage) ≤ 1/8192` and `Pr(miss) ≤ stageBadQ(0)` do **not**
imply their product. On a uniform 8,192-point space with the same
single point causing both events, each marginal and their
intersection are `1/8192`, which exceeds `1/8192²`. Use the disjoint
ideal-coordinate product and `shortage_miss_intersection` only after
establishing the requisite independent factorization inside the
reached cylinder.

### Why the adaptive exchange needs a cylinder-local argument

The `ordinalCoupleEquiv` used by `expect_joint_ordinal_coupled_le`
is a bijection of the **joint** pair `(unread physical answers,
ideal site answers)`. Its expectation identity preserves the ideal
projection *unconditionally* after averaging both coordinates. It
does not imply that the ideal projection is uniform after fixing a
physical answer or conditioning on an arbitrary physical event.
For the smallest counterexample, take independent uniform bits
`x,y` and exchange them: `(x,y) ↦ (y,x)`. The output ideal bit is
`x`. With `E := (x=0)` and `S := (ideal output=0)`, both marginals
are `1/2`, but `Pr(E ∧ S)=1/2`, not `1/4`. The same issue remains
if `S` is called a shortage and a miss is added. Thus neither the
joint equivalence nor a global `shortage_miss_intersection` bound
can simply be multiplied by the reached physical-fiber mass.

The sound route is to partition the reached class into disjoint
observation cylinders **before** the adaptive exchange. On each
cylinder, the already-read physical coordinates have fixed values
and the remaining physical answers have the full uniform law by
`expect_cyl_factor`. Run `ordinalCoupleEquiv` only on those unread
answers and the installed ideal sites. After this joint bijection,
the ideal tape is again uniform on that local product, so its
disjoint Tree and Offers coordinates factor. Establish the
`shortage_miss_intersection` bound *there*, with the local event
being the entire cylinder (hence constant under exchange), then
multiply by that cylinder's mass and sum. This is the same order
of operations used by `expect_joint_cylinder_le` for the ordinary
moment. If the alleged miss event still refers to the pre-exchange
physical tape, a further trace-compatibility theorem must identify
it with the post-exchange Offers event; it cannot be silently
factored.
