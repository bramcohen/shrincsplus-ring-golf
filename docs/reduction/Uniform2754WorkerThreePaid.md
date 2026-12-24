# Which physical wins can be paid?

**Paper result, 24 December.** Fix the physical data, including
the secret and oracle in every record. There are two optimization
problems. [Projection](Uniform2754WorkerThreeProjection.md)
maximizes the *award* with a prescribed comparison test. Here I
maximize the award **minus the signed side cost**, allowing the
fee field of `Dispatch.Retained` to be chosen. This is the quantity
used at the last comparison with the window line. It has a closed
formula.

Take a uniform physical table T and independent fair tape d.
Write W for the table after the reference exchange, V(W) for
the valid physical win bit, ℓ for the local loss bit and p for
the premium bit, both measured on T,d. The maximum is

    Z = E[ V(W) · [ℓ ∨ p] + [ℓ ∧ p] ].                            (1)

The first summand is paid win mass. The second is the existing
double charge subtracted by `MeterTrim`. It is not win mass.
The two can be positive on the same pair. Section 2 gives the
maximizer and proves the matching upper bound.

**A test on W alone.** Run the comparison with the copied words
of W, stopping at the first fresh inside read that is neither
recognized nor assigned. Every valid win on which this happens
contributes a full unit in the first summand of (1). When the
run completes, a product over the unassigned positions gives the
exact conditional value of **both** summands. Section 5 also
gives the exact original and widened keep on the completed part.
These tests need no enumeration of possible continuation tapes.

**Scope.** This is a structural bound for the reference meter.
It has no input asserting that a supplied physical dispatch
already covers the installed wins. Section 6 gives that remaining
quantitative test with all coefficients, including the relation
to [Salt §8](Uniform2754WorkerThreeSalt.md). We assume no lower
estimate for these physical cases for the 2,752 candidate.
Choosing the fee in (1) takes us outside the prescribed
`Execution.supply`. Using [Projection §5](Uniform2754WorkerThreeProjection.md)
directly would require the original fee.

Use the reference definitions at
`63b993cc7d94999003015902f9c563049838c1c2`, with `D/X` denoting
`Uniform2754TransportBottomDriverX.lean`, `O/X` denoting
`D/OuterX` and `F/X` denoting `Uniform2754FinalX.lean`.
Throughout, [P] is 1 if P and 0 otherwise. Flags also stand for
their events within logical operations.

## 1. Invert the exchange

Fix Q, `n = Q−2`, the original outer key k, exterior, fibre,
starts r, digest table H and the selected game. Include any
additional exterior coordinates, such as the independent low half
in Salt §8. Write x for the plugged dispatch. At each table T
use `x.applyAt T`. The secret and the function `oracle : Table →
Hash` are fixed before the table. Use `x.wins` and `Network.Valid`
at that oracle, including consistency for every budget as in
`O/MeterActual` 36–45. Let V be the indicator of their conjunction.

Tables partition by exterior restriction and status mask. Indeed
the status test at a fixed exterior uses `x.select R (fun _ =>
False)`, independent of the representative R by `exterior`.
The nonempty distinct classes are the chunks in
`O/ServiceCover` 34–55. On each chunk S the selected network is
constant, by `O/MeterDispatch.uniform`. Call its actual observed
common data c and specifications ss. For this c, ss and mask the
accepted set is exactly S by `exact_mask` 48–53.

Let `p_T = assignment c ss T n`. It is a schedule. Its key at
position i depends only on the earlier tape entries and no key
is assigned twice on a tape. See `D/Exchange.Schedule` 13–16
and `O/ServiceSlots` 49–61. The open-set property follows from
`O/ServiceOpen.opened` 65–71. In particular changing a table
only at keys the schedule could assign preserves the chunk
and the entire schedule.

Starting at (T,d), visit i in **decreasing** order. If
`p_T.key d i = some l` swap table value l with tape value i.
Otherwise do nothing. Call the result (W,e). The order makes the
test at each step use the original earlier words. Distinctness
gives

    W(l) = d(i)      for every assigned (i,l),
    W(l) = T(l)      on the other keys.                            (2)

These are exactly `O/ServiceCopied.Coupled` 35–37. Hence the
companion W exists and is unique for each T,d, including for
any other representative of the same chunk. The map on
`S × Tape n` is a permutation by `D/Reindex.reindex` 25–44.
For clarity, `maintained` gives `W ∈ S` and `p_W = p_T`.
One inverts the same swaps with schedule p_W in **increasing**
order. At i the earlier entries have been restored, so the
same decision is made. Each single swap is an involution.
This proves the permutation assertion directly as well.

Consequently W is uniform on S and e is independent fair tape.
This holds on the full product by summing the classes. It does
not mean that d is uniform conditional on W. The inverse algorithm
at fixed W reads as follows, starting with uniform e.

    For i = 0,…,n−1 form p_W.key at the recovered prefix of d.
    If unassigned, set d(i) = e(i).
    If assigned to l, set d(i) = W(l) and T(l) = e(i).
    All remaining cells of T equal W.

This gives the exact conditional law. The selections stay
consistent even if a different earlier reply changes every later
assignment. The original table is recovered, not sampled a second
time.

## 2. Optimal signed net for a fixed choice of physical data

Use `O/ServicePrice.loss` with `Network.baseTable` and the premium

    p = [tag(T,d) ∨ alive c ss T d n ≠ 1]

of `O/ServiceSignal` 38. Both are bits. See
`O/PositionAdaptive.loss` 41 and `O/ServiceMark` 43–45.
Write c₀ = [ℓ ∨ p] and o = [ℓ ∧ p]. Take a
`Dispatch.Retained` with award Y(W), the flag of physical win
and keep. Its validity field implies `Y ≤ V`. Denote its
nonnegative fee on T,d by a. In `O/MeterTrim` 38–42 the side
charged on this pair is exactly

    remaining = (1−c₀) a − o.                                      (3)

This follows by the four cases of ℓ,p. The clamp on the fee in
`O/MeterSide.adjusted` is the identity by nonnegativity. The
subtraction in (3) is prior to any positive-part operation.
The actual signed side is the mean of (3) by
`O/MeterTrim.net`, `O/MeterSide.actualSide` and
`O/MeterFamilyCost.actual`.

On a pair with c₀ zero, `Y(W) ≤ a`. This is
`O/ServiceSignal.inclusive` 47–70, using the coupled companion
(2) and the `SignalEvents` produced by
`O/PhysicalRetained.keptRecord`. One can also see it directly.
Below the fee threshold for a held win, absence of the alarm
would give `OutsideOK` and exclusion of `Certified`. A valid win
gives `Passed`. Loss zero means quiet, hence `finish` gives
`Delivered`. Survival one gives `Certified` by `certify`.
This contradicts the exclusion.

It follows on every pair that

    Y(W) − remaining ≤ V(W)c₀ + o.

Average using §1 to evaluate the first term on the award law.
This proves the upper bound in (1) on every nonempty chunk, hence
also before grouping by status or averaging over the earlier
coordinates.

**Attainment.** Keep exactly the valid wins. At T,d take
`a(T,d) = V(copy(T,d))` using (2). This is a function of the
fixed record data and T,d. It does not depend on a separately
supplied companion. For every comparison in
`O/PhysicalRetained.Retained` 34–48 with a positive held win,
the companion must be that very W, so a is 1. The antecedent
`a < 1` is impossible. The fee is nonnegative, validity holds,
and no change is made to any response, grant, tag, mask or
game. Substitution in (3) gives equality pointwise. It is
essential to evaluate the actual signed side here. Using
`no_increase` to charge the entire mean of a would lose the
result.

All constructions work at fixed earlier coordinates. Thus the
maximum is simultaneous over them. At each usable key it is
nonnegative. It also maximizes the positive part of the mean
signed net at that key. The equality is specific to the stated
record type, which permits a terminal fee and checks comparison
under a strict inequality. It is not an online decision rule.

## 3. A deterministic scan, including the first unresolved read

Fix W. Use the actual simulated session of Projection §2 with
W's common data and menus. Start at the compiled tree and empty
log. Run at most n positions, padding a completed session as in
the reference. The following instructions define a *partial*
log with no choices of random words.

* Copy cached answers. Use the fixed fallback on fresh outside
  reads and the fixed signing response, including failures.
* At a fresh inside read q, if there is a slot l, answer W(l).
  If recognized in the selected row, use the stored answer.
* If neither rule applies to a fresh inside read, **stop before
  its reply**. Include its prompt in the scan. Use “complete”
  for every scan reaching the horizon, including padded ones.

The definitions are `O/ServiceActive.inside` 91–93,
`O/ServiceSlots.slot_iff` 45–58 and `D/Recognize.recognized_iff`
63–69. The place of a selected read is `locate q`. The successful
cursor there is unique. The slot and recognition cases are
disjoint. A slot l has `one q = some l`, with l vacant at the
original labels. Recognition supplies an examined output, hence
a legitimate read, whose key at the original labels is `addr q`.
Extensionality of cells identifies its cell with l. This violates
`D/Vacant.vacant` 20–21. In particular recognizing an output at a
slot cannot become possible later by enlarging the public grants
at the same menus.

**All inverse tapes give this prefix.** Projection §3 transports
the local services from a companion T to W on the same d, as
well as the assignment. The transport of public grants, targets
and recognition there uses only a common log through the tested
position, so applies to prefixes too. In detail the local state
is reproduced by `O/ServiceClear.recreate` 73–78. The grant
at that state is the source grant on its history. The safe
one-place patch gives matched menus and the same original
labels, and the second replacement gives W's menus at that
place. For a common released set `D/PlanEq.recognized_same`
then identifies recognition. This argument does not require the
simulated log to have agreed with the honest log. As long as
the scan proceeds, every forced answer agrees by these facts
and (2). Induction gives the assertion, including the prompt
where the scan stops.

**On a stopped scan, ℓ is 1 on every inverse pair.** Otherwise
the pair is quiet and `O/ServiceActive.quiet_row` 103–114
makes the active row at the stop quiet. Work on T with that
pair's tape. The row is selected since its mask and layout
agree, the read is fresh, the slot absent and recognition false.
By `O/ServiceClear.clear_at` 34–67 and `recreate`, every output
satisfying `D/Align.Matches` 19–24 would be recognized at this
prompt. There is therefore no such output. But
`D/Vacant.empty_key` 38–50 gives a key l with
`one q = some l` and `vacant` in this active row. This is
`openCell`, hence `slot q = some l`. At a fresh ask this assigns
l at the stopping position, a contradiction. This is the
slot argument of `O/ServiceActive.on_menu` 73–79. It uses no
conclusion about which word an unresolved read would return.

## 4. Integrate the marks on the known part of the log

For a complete scan even the *value* of ℓ is fixed given W.
Here is a way to compute it. Use T = W, filling d₀ with W(l) at
each assignment and zero elsewhere. This is a coupled pair and
reproduces the scan. Let λ be its loss. For stopped scans put
λ = 1 by §3.

To see equality with the loss of every inverse pair in the
complete case, expand `O/PositionAdaptive.Contains` 39–41.
Membership in `bits` is fixed by the mask and `O/ServiceFamily.freeze`
45–51 removes the blank row. Fix any active row. By
`D/Charges.guess_eq` 71–79 its guesses are the sum of the probe
debits at the original labels v. By `D/Probe` 62–63 and
`D/Action.hit_iff` 60–68 each debit is determined by the layout,
the excluded sets, v and the value of `act.view v` at that
position. The first three agree by the two replacements of
Projection §3, using `D/Replay.replay_data` and `MatchSlots.loss`
for the exclusions. For the last, `D/Retained.released` gives
the first component as `publicSet` of the same source grant on
the reproduced history. The second component is `request` of
the reproduced state. These are the identities used in
`O/ServiceClear` 48–55, before specializing to an ask. They
hold also at signs and padded positions by `recreate`. This
proves equality of every debit and hence of λ. It needs no
equality of tests on hypothetical label vectors.

At each scanned position i use `O/ServiceMark.nextLabel` 34–45.
This gives a target only at a fresh ask. It is determined by the
common prompt and W. In the target transport of Projection §3
remember to use `MatchSlots.leaf` at half degree zero. At an
assigned position a mark is forced precisely when this target
is `some (Menu.label (W l))`. Let F be the event of at least one
such mark. At an unassigned position put mᵢ equal to `Menu.mass`
of the target if present, zero otherwise. Form

    b(W) = 1 − [¬F] ∏_{unassigned scanned i} (1−mᵢ).                (4)

Every mᵢ is at most ⌈2⁶⁴/131⌉ / 2¹⁸⁵ and strictly below one by
`O/ServiceMark.targetRate` 55–64 and `Uniform2754Menu` 92–98,
120–131. Empty products are one. Conditional on W, the scanned
positions and the assignment on them are fixed. At unassigned
positions d(i) = e(i). No condition was imposed on e, including
at positions with predicted labels. Independence proves that
(4) is the exact probability of at least one mark on the
scanned positions. For a stop, this **includes** its position,
which is unassigned. The continuation may depend on that
word, but no continuation can undo such a mark.

On a complete scan, the alarm `tag` is fixed by the log as in
Projection §3. Hence, writing π for the conditional mean of p,

    π = 1 − [¬tag] · (1−b),   q = λ + (1−λ)π,    h = λπ.           (5)

Here q and h are the conditional means of c₀ and o given W.
On stopped scans q = 1 and h = π ≥ b. So (1) becomes

    Z = E_W[Vq+h] ≥ E_W[Vq+h₋] =: Z₋,                             (6)

where h₋ uses (5) on complete scans and b on stopped ones.
The error is at most the mean of [stop]·(1−b). A coarser
upper bound on Z, sometimes more accessible before conditioning,
is E[ℓ+p], since c₀ + o = ℓ+p. The prefix estimate in (6)
uses no choice of how to simulate beyond a stop.

## 5. The original retainable award on complete scans

Use G of Projection (1), which maximizes the award under the
prescribed `O/PhysicalKeptExecution.Execution` test. For G⁺
use the additional exception in Salt §8. Let η be
`¬tag ∧ clear` and η⁺ be `η ∧ ¬B`. Both are determined by a
complete log. For a valid win let P be its honest session and j
the first disagreement of a fixed response on P as in Projection
§2. In particular j can only be a fresh outside ask or a sign.
On complete scans the exact awards are

    G  = V · [¬η  ∨ (j absent ∧ F)],
    G⁺ = V · [¬η⁺ ∨ (j absent ∧ F)].                              (7)

Set both to zero when V vanishes. The absence of *any* eligible
continuation in the first case of Projection is reduced to just
a test on this log.

Indeed every legal simulation follows the scan, so there is
exactly one legal log. If j exists it agrees with P until the
command at j, uses the fixed differing reply and then has the
unique continuation. Thus the outside defect E is exactly η,
or η⁺ for the enlarged keep. If j is absent the honest log
itself is legal by Projection §2. Hence the scan ends at the
honest terminal state and `Delivered` holds. It remains to test
certification when the log is eligible.

* With no assigned mark we can choose values avoiding all
  unassigned marks simultaneously by (4), since its complement
  has strictly positive probability. The resulting inverse pair
  has `alive = 1` and is delivered. By `O/ServiceFinish.certify`
  67–81 it is certified. This needs no quiet-row hypothesis.
  The terminal defect C holds.
* An assigned mark comes from a fresh inside read q at a slot
  l. Use the self companion W. By `O/ServicePeek.found` 74–85
  the predicted label is the active row's target. The submitted
  answer on P is W(l), so `D/Output.protectedHit` 20 holds.
  The read belongs to the honest log tested in
  `D/Account.Faithful` 26–33. But `D/Authentic.Produced` 25–30
  would give a recognition in this row for this address at
  some time before n. Vacancy forbids this at **every** time by
  §3. Therefore C fails. As in Projection §3 this recognition
  test is invariant across all coupled representations of this
  log. In particular a different tape cannot supply a missing
  witness.

This proves (7). No assertion that a forced mark elsewhere
repairs an outside disagreement is needed. The enlargement
only changes eligibility. On stopped scans Projection still
applies. Even without testing the suffix one can keep valid wins
when the scanned prefix already has a failed `clear` trial on
a visited message, or for G⁺ when it already contains B. All
continuations retain the visit or ask, by the insertion
recursion of `O/Visited` and `O/PhysicalExecution` 54–58.
Otherwise zero is a safe lower bound on the award there, even
though (6) already gives full signed credit for the valid win.

## 6. The installed comparison that would suffice

Use the usable subprobability ρ of Projection §5, including the
optional product exterior of Salt §8. It contains the **full**
uniform table W. Include the inverse tape e independently to
obtain the original forward T,d product by §1. Denote this law
on earlier coordinates and T,d by ν. Use 3 ≤ Q ≤ 2¹²⁷+2 and
n = Q−2. Let Lwin be the usable installed mass of Projection §5,
and put

    Z̄₋ = ∫ (Vq + h₋) dρ,          S̄ = ∫ f J dν,
    f = 2⁻¹²⁸,      R = n/2²⁷²,    C = n(17/2²⁵⁶ + 4/2²⁷²).

Here J counts salt-shaped simulated asks including repeats.
Take S̄ = 0 if using only the original family inequality.
Under the physical data, key law, top installation inequality
and fitted schedule hypotheses specified below, a sufficient
test is

    Lwin ≤ Z̄₋ + S̄ + C.                                           (8)

One may use the exact h instead of h₋. In particular a valid
win with a stop, local loss, alarm or assigned mark is fully
credited, irrespective of disagreement j. The other complete
valid wins receive the exact fraction b of (4). The overlap
credit is additional.

**Relation to the earlier tests.** For any held win indicator
Y ≤ V, define

    Aᵧ = ∫ Y dρ,   Uᵧ = ∫ Y(1−q) dρ,   Δᵧ = ∫ ((V−Y)q + h₋) dρ.

These obey the exact identity

    Z̄₋ = Aᵧ − Uᵧ + Δᵧ.                                             (9)

For Y = G, Uᵧ ≤ R. Indeed `inclusive` on the neutral pairs gives
`Y ≤ surcharge` by `O/PhysicalKeptExecution.supply` 66–89.
Average over the **entire** product, bounding the resulting
nonnegative surcharge mean by the `ready_rows` argument of
Salt §8. Usable mass is at most one. For Y = G⁺ use the record
with fee surcharge + B there. It gives

    Uᵧ ≤ R + ∫ B dν = R + ∫ f D dν,

where D counts distinct low labels. This uses precisely the
extra independent low half and unchanged dispatch of Salt §8.
In both cases Δᵧ is nonnegative. Substitution in (8) therefore
allows the following strengthening of Salt (7) for Y = G⁺.

    Lwin ≤ A⁺ + ∫ f (J−D) dν + Δᵧ + 17 n/2²⁵⁶.                   (10)

Indeed `17 n/2²⁵⁶ + R ≤ C`. For G the corresponding sufficient
right side is `A + S̄ + Δᵧ + 17 n/2²⁵⁶`. Formula (9) explains why
only wins *not already held* enter the first term of Δᵧ. The
overlap enters even on nonwins. The native test (8) needs no
estimate on Uᵧ, no low-half independence for B and no choice
between G and G⁺.

### Proof of sufficiency and the surviving hypotheses

At each usable key k take the legal finite exterior law, basis,
dispatch and fixed record inputs of §1 at all fibres, starts
and digest tables. Use the maximizing `Retained` of §2 on this
same family. Let zₖ be its mean signed net and Sₖ the mean of
fJ at k. Then zₖ is the conditional version of (1). In particular
zₖ ≥ 0 and its usable integral is at least Z̄₋. Pay zₖ + Sₖ
at this key. For every permitted lifetime and row, the family
inequality of Salt (3) gives

    audit amount + Sₖ ≤ line + actual signed side,

so this pay is at most the line. The proof uses the unaltered
driver of the family. For Sₖ zero this is exactly the subtraction
in `F/Kept21.physicalNet` 50–77, with `physicalGap` 31–36 zero
when the amount is zₖ. With positive Sₖ use the strengthened
inequality before subtraction. Use both game identifications of
`physicalNet`, with lifetime 2⁴⁰ and zero retry exponent in
`rareCost` on the weak usable case. Unusable keys keep their
installed trial probability, at most one. No top allowance
is charged for them a second time.

More explicitly, keep the keys and failure map with the required
`Laws`, valid common program and data, `LocalMatches` wherever
used to derive the installation bound, and the same fit and
schedule hypotheses as `F/Averaged.underAverage` 44–72. Assume
the top bound on actual by 2⁻¹³² plus `biasFactor` times the
whole installed mean. Set `Comparison.amount` equal to pay and its gap to
zero. The preceding line bounds give `main` and `rare` for
every required row as in `F/Averaged` 29–42. The bad-key bound
gives `other`. Now use the `strongSchedule` and `weakSchedule`
estimates of `underAverage` 57–72 on this pay with no
subtraction. Apply `F/Outer.mixed_horizon` 49–57 directly.
This puts C **outside** the expectation. Adding C on usable
keys only would multiply it by the usable mass and would not
in general suffice. The installed mean is at most the mean
pay plus C by (8), adding the identical unusable contribution
on each side. This proves sufficiency.

The remaining input is a **lower estimate** on the right of
(8), or (10), relative to Lwin for a lawful choice of physical
data. The formulas give no presumption that those data exist or
that the simulated fixed replies agree with honest signing.
Nor do they substitute a table law conditioned on a chosen mask
for the physical product. They are reductions of that input.

## 7. Referee checks

Verify the order of the swaps and strict prefix dependence in
§1. In §2 check that the fee is a lawful function on T,d, that
the comparison uses a strict threshold, and that both occurrences
of `actual` use the signed amount. In §3 test the transport of
the prefix before any honest agreement, and the use of
`Clears` to exclude `Matches` at a stop. In §4 check the actual
view in the probe, the prediction at the stopping prompt and
independence of the **inverse** tape. For (7) check the priority
of j even with an assigned mark, the membership of the read in the
honest session, and all later possible release times. Finally
keep the usable law unnormalized, check the unchanged physical
line in Salt (3) if adding S, subtract Uᵧ in (9) and use only
one outer C.

Run `python3 -IB scripts/Uniform2754WorkerThreePaid.py` here. The
[script](scripts/Uniform2754WorkerThreePaid.py) exhausts 339 adaptive
schedules with two cells, three positions and two words, and
43 with two cells, two positions and three words. It checks all
14,331 input pairs across those schedules. There are 128 fee
comparisons on two-element fibres, 500 complete and 872 stopped
abstract mark cases, 81 credit identities and 24 budget cases.
Some stopped examples use a later target depending on the word
at the stop. Python 3.11 and 3.14 agree with stdout SHA-256
`76a6234e7171747fb69867ba15301eb3722bd8f1487d39acee926c22b0f30228`.

These are finite checks of the accounting and of the exchange
with fixed schedule per class. The script assumes the stop
implication and fixed-prefix properties. It does not instantiate
the service, prove its recognition or transport facts, or test
an inequality for installed mass. The paper arguments and open
hypotheses above are essential.

For [negative checks](scripts/Uniform2754WorkerThreeRejections.py)
run `python3 -IB scripts/Uniform2754WorkerThreeRejections.py` with
the Projection, Salt and Paid scripts. For each file it verifies
the source and output hashes and tries one in-memory edit at a time.
All fourteen Paid edits trigger assertions. They include
reversing the exchange order, losing the overlap subtraction
and skipping the target on a stopping prompt.
