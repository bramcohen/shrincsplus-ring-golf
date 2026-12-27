# Three costs at the 2,752-byte failure mask

**The mask determines which places survive. The scan point
determines how much mass they carry.** At a fixed scan point
one can vary the mask in the comparison, the weak price and
the records proof. Changing from the 2,754-byte signer also
changes the scan point. In fact the two ranges of acceptance
probabilities are disjoint (§2).

This note proves three statements on paper at
[the seven mask specializations](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPTopsMask.lean#L1-L18)
in `1ee59c37` and at their
[installed versions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a1341891cf472b8a9d489fd0acdd9a80a0962cf5/src/Uniform2752FinalPTopsAvg.lean#L10-L20)
in `a1341891`.

* A single family of priced readers gives the pointwise
  comparison. Only a **joint mean** is needed to relate the
  reader payments to physical wins (§§3,6).
* Given that comparison with bounded counters, a common row
  and a maximum over the coins supply the literal existential
  weak bill, including for varying carries. The short bill
  also follows (§4).
* For given records, minimize the retained reward over every
  way of representing a raw table. This gives an exact test
  for the existence of the environment's raw witness. The
  remaining inequality charges the full fee. The adjusted
  proof can use a smaller debit (§5).

Constructing the physical reader, bounding the total loss and
providing cell receipts remain separate obligations (§6).

## 1. Which statements need which proof

Write `q = Q−2` in naturals, with `3 ≤ Q` and `q ≤ 2^127`.
Write [x]₊ for the nonnegative extended cast of a rational
and use truncated subtraction on extended quantities.
For the given opponent use the full [run domain](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752RunDomain.lean#L34-L44).
For each fixed installed coefficient draw ρ put

    D = runDomain2752 opponent,   k = (sk,x) drawn from original D,
    f = mask L Wρ k.

Use the [normalized source and witnesses](Uniform2754WorkerThreeFailureScope.md#22-the-arguments-of-the-lean-mask).
In particular the leaf field uses the physical success bit,
including inactive successes. The other three fields refer to
completed zero returns with the extensions specified there.
[The law theorem](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FailureMask.lean#L225-L226) needs the
[four local bounds](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FailureMask.lean#L193-L201). The [first-pass argument](Uniform2754WorkerThreeLocalRows.md#5-the-row-and-its-cover)
gives them subject to its machine hypotheses. The pointwise
arguments below work for **any** four sets, without these
probability estimates.

Here is the input map. In the names below omit
`witnessed_point2752_36c` and the suffix `_mask` or `_avg`.
The three middle columns refer to explicit hypotheses.

| Top | Comparison | Existential weak bill | EnvironmentP | Other relevant inputs |
|---|---|---|---|---|
| [underAverage](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPTopsMask.lean#L52-L67) | yes | no | no | General point, ledger, schedules, counter bound |
| [Cells](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPTopsMask.lean#L96-L124) | no | yes | no | Short, window data, unit and bridge for a supplied pay |
| [Comparison](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPTopsMask.lean#L156-L180) | yes | yes | no | Short, loss and top |
| [ComparisonTrue](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPTopsMask.lean#L212-L239) | yes | yes | no | As above, two direct tables |
| [Records](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPTopsMask.lean#L265-L295) | derived | yes | yes | Retained records, debit, other, short, loss and top |
| [RecordsB](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPTopsMask.lean#L321-L351) | derived | yes | yes | Same, with CellDataB |
| [RecordsGap](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPTopsMask.lean#L377-L400) | derived | no | yes | Retained records, other, loss on gapOf and top |

The short and weak predicates in the two Comparison tops
and first two Records tops apply to `pay k = amount k − gap k`.
Cells asks for them on its own pay. The occurrences of
`strong f` and `usable f` in the guards still decide which
**keys** must satisfy the inequalities. A proof by cases on
the old keys alone need not cover these keys.

## 2. A single decoder and two disjoint ranges

The [thresholds](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/MomentKeyMass.lean#L12-L22) on the numbers
of leaf, branch, suffix and top failures are respectively

    strong     (614407, 82,  2, 0),
    usable     (614407,145, 12, 5).

In particular strong implies usable. For a place p let K(f)
contain p exactly when its four projections avoid their
respective sets, as in [keep](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Alias29Census.lean#L29-L34).
Write M(f) for the sum of `rawMass p` on K(f). With
Z = 2826625351680, the
[mass bound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Alias29Masks.lean#L92-L117) says

    M(f) / 29 ≥ Z − 36 (|leaf| + 512 |branch|)
                  − 512·4992·6 (|suffix| + 512 |top|).

Thus M(f)/29 lies between 2826571050756 and Z in the
strong case and between 2787157849860 and Z in the usable
case. The upper bound follows by retaining every place.

Take Π = [point2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPPoint2752.lean#L17-L25). The
[old limit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754DrawDigest.lean#L6-L8) was `4379·98791`
with [151 labels per base multiplicity](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754DrawExactDraw.lean#L10-L13).
The new parameters are `h = 197`, `K = 29h = 5713`,
`T = 75723` and `K·T = 432605499`. Use the
[new carry type](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754DrawPExactDraw.lean#L10-L13) and
[limb test](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754DrawPDigest.lean#L36-L41). For the physical
choice, if the ordered top operands are Y₀,Y₁ and the last
place digit is d, set

    τ(p) = ⌊Y_(1−[d≥256]) / (5·2^19)⌋ mod 75723.

Use τ on the first argument of the carry and ignore the
other four. See [Issue log §4](Uniform2754WorkerThreeIssueLog.md#4-a-compatible-failure-mask)
and [the exterior choice, including the default](Uniform2754WorkerThreeStatus.md#23-the-public-key-and-carry-are-fixed-before-the-menu).
The algebra also works for an arbitrary carry of the right type.

For the [strong game](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754FinalPStrong.lean#L19-L25),
[postedMasked](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPPostedGame.lean#L35-L38) puts the four sets
in [one mask](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Alias29Sampler.lean#L7-L23). For the
[other usable game](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754FinalPSetOmit.lean#L44-L46),
[Wide.data](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Alias29ExternalWideLoss.lean#L17-L23) uses
[ofFailures](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Alias29ExternalWide.lean#L17-L31) and
[good](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754FinalPDraw.lean#L19-L31) applies K(f) after a bare
check. In both cases [decoderP](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPOuterDecoderP.lean#L40-L55)
returns the **whole input** exactly when the limb, carry and
membership tests pass. Indeed [check](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754DrawPLaw.lean#L18-L28)
is false on a failed limb test, regardless of `read`'s default.
On success its allowed-set test is either K(f) or unrestricted,
with K(f) then applied separately. For the physical carry this
is [the option identity](Uniform2754WorkerThreeIssueLog.md#51-the-actual-answer-and-the-option-table).
For an unusable f the decoder always returns none.

Put

    A(j) = 2^81 · 39 · 135 · 255^15 · 16773 · j / 2^256.

This gives the [old](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754Signing.lean#L9-L10) and
[new](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754DrawPCallsDraw.lean#L76-L80) bare probabilities at
j = 4379 and 5713 respectively. In either usable branch at Π,

    Pr[G.acc = true] = A(5713) M(f)/(29 Z).                        (1)

For the strong branch use [pass_prob](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754DrawPLaw.lean#L65-L71),
the linear dependence of `odds` on M(f), and the bare
probability. Equivalently apply [draw](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754FinalPDraw.lean#L33-L57)
to the identical test. For the other branch use
[the wide pass probability](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754FinalPSetEvent.lean#L45-L52).
This is the probability of one live option, before any retries.

**Consequence for reuse.** In an [old scene](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754TransportBottomDriverOuterTier.lean#L33-L47)
the same projection is at most A(4379), by
[pass_prob](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754DrawLaw.lean#L67-L70) and [odds_hi](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754DrawPrice.lean#L14-L22)
or by [the wide identity](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754FinalEvent.lean#L87-L93) and
[freq_hi](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754FinalDraw.lean#L17-L26). But

    5713 · 2787157849860 > 4379 · 2826625351680.

So even changing the sets and carry cannot give equality of
the old and new games at a usable key. In particular
[comparison_of_records](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPComparisonOfRecords.lean#L49-L64)
uses the [old book](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754TransportBottomDriverOuterPhysicalKept.lean#L47-L54).
Its `mainGame` or `rareGame` premise at any such key and
record would imply equality on [the acc projection](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Alias29External.lean#L34-L43).
Use the [P scenes](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPOuterTierP.lean#L46-L69) instead, or price
the P game directly below.

## 3. Comparison from the posted reader

Use [Comparison](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPAveraged.lean#L65-L85) at Π. Write
`quote(q,G,A,L,w)` for the [rational mean](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPSchedule.lean#L85-L87)
of the stopped charge. On a given key take a finite coin
law μ, inputs vᵢ, drivers Aᵢ and counters nᵢ. Fix all of them
before choosing a lifetime L or price row w.

* If f is strong, bound amount by gap plus the cast of
  `Eᵢ quote(q,Gᵢ,Aᵢ,L,w)` at the strong games of §2,
  for **every** w and
  [permitted L](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Alias29ColumnStopped.lean#L26-L32). These are
  `2^40` and also q when `q ≤ 2^40`.
* If f is usable but not strong, use the other games of §2.
  Bound amount by gap plus the cast of
  `Eᵢ (quote(q,Gᵢ,Aᵢ,2^40,w) + 1 − tries(Π,h,vᵢ.t)^nᵢ)`
  for every w, where h is the usable proof.
* Otherwise require amount at most one. There is no charge
  against gap needed in this case.

The cast in each price is **after** the coin mean. The games
use the same f for all i. The [old comparison](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754FinalAveraged.lean#L29-L42)
has the same quantifiers.

### 3.1 An amount for which this is a theorem

Here is a sufficient construction for the extended reader,
allowing an arbitrary distribution of service data at k.
It avoids any need to sample an entire uniform menu table
conditional on f.

For each usable k draw auxiliary data b from a rational law
on a common finite type. For example, take a fixed choice of
all data except the starts and message replies, then an
independent player tape and the fibre draw described below.
The following choices may depend on k,b.

1. Choose [an input](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754FinalPEvent.lean#L48-L52) with
   `oth = pure false`. Use the applicable G in §2 and set
   `dd = decodeLaw (decoderP Π v f)`. Then
   `𝒮[accDist (config G)] = 𝒮[dd]` on both branches by
   [the decoder identities](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPOuterDecoderP.lean#L45-L55).
2. Supply the tree, [policy](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPExtMeterBaseB.lean#L47-L67)
   and family of channels V(d) of
   [posted_pay_ext](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPExtMeterBound.lean#L484-L495).
   Require safety for each permitted lifetime and
   [Timed V 0](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754TransportBottomDriverLiveTimed.lean#L42-L45). In particular at
   history length j, agreement on tape word j must suffice
   for equality of the grant, payload, fibre and other fields
   for every history of that length, j < q. The
   policy and tree are fixed before the tape d, starts r
   and option table H. Check validity, available slots, both
   idle rules and the probability of a mark on **every**
   state required by the policy. With
   [a rate consuming s slots](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPExtMeterRates.lean#L32-L44),
   the fee g and hit bound h satisfy

       0 ≤ g ≤ s·2^−128,      0 ≤ h ≤ 1,
       g + h ≤ s·2^−128 + 1 − (1 − (c − 2^−128))^s,
       c = (2^59 + 131)/(131·2^179).

   Here [c](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Alt131.lean#L104-L105) is the base rate. The
   memory and unused slots live in the reward calculation.
3. Draw d from `fair q`, r from the tabulated start law and
   H from the independent tabulation of dd, independently
   conditional on the choices above. Let A(d) be the player
   obtained by projecting V(d) as in `posted_pay_ext`, with
   [rewardExt](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPExtMeterBaseB.lean#L97-L105). Evaluate
   [readout](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754TransportBottomDriverVisible.lean#L41-L55) at the terminal core
   of this player with lifetime `2^40`. It charges the sum
   of fees plus one indicator for signal **or** any mark.
   The reward reads the core with `otherBad` reset.
   Write Pₖ for its mean over b,d,r,H.

Then `Comparison` holds with amount Pₖ, gap zero, coin (b,d),
driver A(d), v as above and n identically zero. On unusable
keys choose any amount in [0,1] and any total data of the
same types, for instance a zero carry, a quiet input and a
stopped driver. Use arbitrary such defaults for zero-weight
coins if necessary.

**Proof.** Fix k,b. For a second permitted lifetime both
lifetimes are at least q. Hence [Scene.both](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754TransportBottomDriverOuterPack.lean#L50-L56)
gives the same terminal core for every r,H,d. All readout
fields agree. Thus the mean at k,b is the left side of
`posted_pay_ext` at each required L. Its right side is the
mean over d of the [cast quote](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754TransportBottomDriverLists.lean#L45-L47).
Each quote is nonnegative by the same two terms as in
[nonnegative_quote](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPExtMeterQuote.lean#L52-L58),
namely the stopped cost bound and `leaveNN`. We can therefore
take the cast after averaging over b,d. This is the required
main price, or, at L = `2^40`, the rare price because
`1−tries^0 = 0` even for tries zero. This proves all fields.
In particular no choice of b depends on which row will be
used to price this reader.

### 3.2 Which randomness can be fixed

In the physical use take the normalized x of §1. Ignore the
old entries overwritten at installation. The entire vector f
is independent of the **values** at the salt seed and message
requests in the following pointwise sense. The fixed sets F(i)
in [the witnesses](Uniform2754WorkerThreeFailureScope.md#22-the-arguments-of-the-lean-mask)
exclude these cells. Varying their entries preserves the set
of extensions defining each upper predicate, the higher data
for each carry and the normalized leaf test. This also applies
to the clear test. The choice of τ in §2 is constant under
these variations.

Split each seed reply into its high 164 and low 92 bits.
Keep the high parts. For the payment on the full key k
ignore the low parts and the message replies in x and use
fresh r,H as in step 3. For the physical carry first include
i from `SF dec` in b, with dec already fixed before i.
Use `H ∼ ST dec` and restore message replies by
`Y = combined i H`. The two independent draws give uniform
Y by [raw_ev](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754TransportBottomDriverOuterRawLaw.lean#L47-L55). On support,
H is the decoding of those same replies by
[Issue log §5.1](Uniform2754WorkerThreeIssueLog.md#51-the-actual-answer-and-the-option-table).
Use the usual seed and message address separation and
[the product calculation](Uniform2754WorkerThreeStatus.md#21-four-disjoint-sets).
For each fixed ρ,sk and remaining x, summing over the ignored
coordinates in the original experiment gives exactly these
fresh laws. This identity concerns the **mean**. It does not
compare an individual fixed table's win with a fresh draw.

The argument permits any further disintegration of b before
r,H,d. In particular a conditional law on a nonempty class
of physical statuses is allowed. Keep its actual weight as
in [the class calculation](Uniform2754WorkerThreeStatus.md#31-the-status-and-the-key).
All the sums can use a common coin type by embedding the
finite supports in a disjoint union with zero weights off
the current component. If using a service path to compute
Pₖ one still needs its identification with this readout,
including the releases, cache and terminal replay. The full
reader law is taken before testing completeness or a win.

## 4. Supplying the literal weak and short bills

Take **any** Comparison at Π and put `pay = amount − gap`.
Assume `nᵢ ≤ 2^41` for every coin in the support at the key.
This follows immediately for §3.1 or records. It is an extra
sufficient hypothesis if the supplied counters are arbitrary.
The two Comparison tops take the existential weak bill as a
premise and do not impose this counter bound on their input.

### 4.1 One row for all coins

Fix a usable, nonstrong key and a proof h of usability.
Put `a = Wide.data h`, with [mean](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Alias29ExternalWide.lean#L73-L76)
written as μₐ. Choose w depending only on q as in
[weakScheduleLP](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPScheduleLP.lean#L81-L99).

* If q ≤ 2^48 take `Sm.w` with cap 8.
* Otherwise use `tightCovered` to take w in `tightTable`
  with `w.lo ≤ q ≤ w.hi`. This uses the upper bound `2^127`.

In either case `2^40+w.cap ≤` [Weak.Nmax](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/WeakRate.lean#L15)
`= 2^40+71761947897`. Define

    B = q (c + A(5713) μₐ(2^40+w.cap)) + early,
    early = 16 μₐ(min(q,2^40)+8) + 2^−344                   if q ≤ 2^48,
            2^−367 + 2 w.cap μₐ(min(q,2^40)+w.cap)         otherwise.

These are [cost](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754FinalPPay.lean#L37-L38) and
[earlyCharge](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754FinalWeak.lean#L13-L15). For **each** i,
`short` in the first case or `reg` in the second gives the
early premise of [fixedCost](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754FinalPFixedCost.lean#L27-L38),
exactly as in the schedule. Hence

    quote(q,Gᵢ,Aᵢ,2^40,w) ≤ B.

Take j maximizing `1 − tries(Π,h,vᵢ.t)^nᵢ` on the support.
A finite probability law has nonempty support. With `t = vⱼ.t`
and `n = nⱼ`, averaging the summands of the rare cost gives

    rareCost ≤ B + 1 − tries(Π,h,t)^n = weakBill(Π,h,q,w,t,n).

Now `Comparison.rare` and truncated subtraction give the
[literal weak field](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPWitness.lean#L81-L84) on pay,
using the [definition of weakBill](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPPrice.lean#L98-L101).
No ledger estimate has been used. For nᵢ identically zero the
right side is just B, with any one of the carries and n = 0.
The row choice precedes the averaging. Choosing a possibly
different row from `postedChoose` at each i would not prove
this bound on the common-row quote.

The [2,754 weak formula](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754FinalWitness.lean#L22-L39) has
the same early term and mean as functions of the sets.
Replace its bare rate, carry and retry law. The
[posted tries](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPScan.lean#L220-L231) start at fuel `2^26`,
cache `(f.top,∅)` and budget 26. The five possible top
failures leave 21 in the lower estimate. The one-request
complement is at most `2^−272`. The bound also holds for
[tries25](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPFuel25.lean#L54-L68) at fuel `2^25`. These
estimates use the lower live rate `1/120000` and
[tilt](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Alias29ExternalWideLoss.lean#L49-L51) `1/8192`
through [advance](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPScan.lean#L72-L78). For positive n
the retry term is at most `n·2^−272 ≤ 2^−231` by the union
bound. The posted [config](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Alias29External.lean#L41-L43)
still uses `2^26`. Agreement with the physical walk through
`2^25` needs the [first opening on complete rows](Uniform2754WorkerThreeIssueLog.md#53-using-the-posted-walk-unchanged).
It does not follow from n = 0.

For the alternative schedule conclusion take
[ShortWeak Π 6 (28688/10000)](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPInterval.lean#L150-L160).
With the clean estimate from the ledger, the coefficient
of q in B is at most `2.8688/2^127`, the early payment at
most `q·0.1/2^127` and retry at most `allowanceAt q / 1000`.
[weak_total](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754FinalPCases.lean#L45-L56) and
[weakField_of_comparison](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPWitnessUA.lean#L90-L106)
give `pay ≤ [3·allowanceAt q]₊` directly. This latter result
is what RecordsGap uses. It alone would not give the
existential inequality above.

### 4.2 The strong short case

If f is strong and q < 380688 use L = q and w = `Sm.w`.
For every coin, [postedShortRaw](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754FinalPPostedCap.lean#L19-L40)
with the same ShortWeak data bounds the quote by

    q c + 22 average(uᵢ,q+8) + 2^−344 = shortBill(6,q,uᵢ),

where uᵢ is the key of its posted spec. Here
`380688·A(5713) < 6`. The [short bill](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPWitness.lean#L69-L78)
uses `6+16`, whereas the old coefficient was 20. Maximize
this bill over the coin support, average, and apply
`Comparison.main` and truncated subtraction as before.
This proves the short existential.

For q ≥ 380688 the [window construction](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPWitnessFromComparison.lean#L63-L82)
uses a common row and `splitBill`. There is a distinction
for the Cells top. Its separate data premise asks for a
bound by [splitRisk](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Alias29ColumnStopped.lean#L31-L50), the
mean of per-coin infima. Bounding pay by the mean at every
common row and lifetime need not bound it by that quantity.
For example two equally weighted coins with prices (0,2)
and (2,0) on two rows have mean one on either row and mean
individual minimum zero. Use the Comparison route for a
common-row proof.

## 5. What a literal environment costs

This section concerns the three Records specializations. Fix
k, including f, and all their record parameters. In particular
provide the [Retained](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754TransportBottomDriverOuterPhysicalRetained.lean#L34-L49)
objects for **all** e,i,r,H, even outside the support and
even on unusable keys. Their games are
`((p k e).scene f).game`. The hypotheses on validity and on
coupled destinations are part of those objects. At an
unusable key there is no further environment requirement.
For the rest of the section fix a usable key.

### 5.1 A necessary and sufficient test

Use [EnvironmentP](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPOuterKeptP.lean#L108-L115). At e put
`dec = decoderP Π (p k e).value f`. Draw e from ξₖ,
r from its scene's salts and U from
[counting Table](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754TransportBottomDriverOuterLaw.lean#L70-L75). Let

    Dₑ(Y) = { (i,H) in supp(SF dec) × supp(ST dec) | combined i H = Y },
    m(e,r,U,Y) = min over Dₑ(Y) of winsAtP((e,i),r,H)(U).

The [combination](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754TransportBottomDriverOuterFrames.lean#L36-L38) uses only the
entry of i at the chosen option in H. Every Dₑ(Y) is
nonempty. Apply `raw_ev` to the indicator of Y. Its right
side is `1 / #Rows > 0`, forcing a supported representation
on the left. The minimum exists and is zero or one since
[winsAtP](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPOuterKeptP.lean#L66-L78) uses the kept-win flag.

Write UFee for the mean of the recorded fee over e,r,U,
independent i,H conditional on e, and the final fair tape.
Use the full table law just specified. Then the environment
exists **if and only if** both

    amount k ≤ E_{e,r,U,Y} m(e,r,U,Y) + raw k,                      (2)
    UFee ≤ q·2^−272 + b k.                                         (3)

Here Y is uniform on Rows in (2), and the mean of the
indicator uses the nonnegative cast. In (3) the inequality
is rational.

**Proof.** By `cover`, every candidate g is at most every
term of the minimum, hence at most m. By `nf` it is
nonnegative, so [rawAverage](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754TransportBottomDriverOuterPhysicalRaw.lean#L43-L51)
is monotone on these functions. This proves necessity of
(2) from `rawLaw`. Conversely choose g = m, including on
zero-weight e and r. This gives exactly `nf`, `cover` and
`rawLaw`. Finally `retry` is (3) by
[exact_billed](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754TransportBottomDriverOuterPhysicalSample.lean#L43-L50),
[supply_eqP](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPOuterWiredP.lean#L49-L58),
[the tape mean](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754TransportBottomDriverOuterServiceBill.lean#L63) and
[retryShare](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754TransportBottomDriverOuterPhysicalAccount.lean#L48).
Use nonnegativity of the fee in converting the mean.
Equivalently unfold `billed` directly as a rational sum.

If the kept reward depends on i,H only through Y then
the minimum equals that reward for each representation.
Otherwise a mean over representations could overstate (2).
There is a second normalization to check. If at fixed e the
kept flag is supported only on a class S of U, its contribution
to (2) is the class mean multiplied by `#S / #Table` for a
nonempty S, and zero for an empty S. Conditioning on f does
not change `counting Table` in this definition. Thus a proof
on a class of fixed physical status needs a separate argument
to supply (2) with the intended amount. Section 3 instead
allows that class law directly in the reader price.

For the literal records proof add

    [q·2^−272 + b k]₊ + raw k ≤ gap k                               (4)

on usable keys and amount at most one on the rest. Then
[comparison_of_recordsP](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPComparisonOfRecordsP.lean#L51-L87)
uses `accountP` followed by the posted price at the same f.
The counter is zero. In RecordsGap,
[gapOf](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPTopPoint36RecordsGap.lean#L43-L70) sets gap to the
left side of (4) on usable keys and zero elsewhere. The
global loss still has to pay this entire debit. Increasing
b to satisfy (3) cannot remove the debit.

### 5.2 Transfer of the fee argument

The [old environment](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754TransportBottomDriverOuterPhysicalKept.lean#L94-L106)
uses a direct debit plus an auxiliary residual with a
pointwise bound in mean over i,H at each e,r,U,d. The
[old fee proof](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754TransportBottomDriverOuterPhysicalKept.lean#L78-L90) can be
used as a pattern if the debit is justified for the **new**
scene, joint law and fee. The new `retry` asks directly for
(3). A one-request estimate on `tries` says nothing by itself
about all the other terms of that fee.

For example, with [adjustedFee](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752AdjustedFee.lean#L92-L108)
let L and P be the loss and premium flags, and W the kept-win
flag on the moved table. Write R for `eventMeanP`, the mean
of `1[L=P=0] W`. The definition gives the exact identity

    UFee = Pr[L=1 or P=1] + R.

The [trimmed quantity](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752AdjustedComparisonP.lean#L107-L121)
is `R − Pr[L=P=1]`. Thus (3) for this fee would require
paying the whole union as well as R. A bound on R gives
no such estimate. This distinction holds for the **same**
failure sets and decoder.

There is a separate formal route. With the appropriate
[validity proof](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752AdjustedFee.lean#L139-L157) and fee equality,
(2) supplies [AdjustedEnvironmentP](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752AdjustedComparisonP.lean#L69-L83).
Replace (3) and (4) together by `[R]₊ + raw k ≤ gap k`
and apply [comparison_of_recordsP_event](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752AdjustedComparisonP.lean#L180-L195).
Or show `R ≤ q·2^−272 + b k` and retain (4) via
[comparison_of_recordsP_retry](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752AdjustedComparisonRetryP.lean#L49-L66).
Both yield Comparison with n = 0. They require the indicated
mean on the original record law. Neither asserts the literal
`EnvironmentP.retry` for that fee.

## 6. Averaging over installed coefficients

Take the [installed draw](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752MachineTransfer.lean#L134-L139)
ν, a uniform layout then a uniform raw table in its fibre,
and use the joint key `(ρ,sk,x)` with conditional law
`original D` at ρ. In the
[product theorem](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a1341891cf472b8a9d489fd0acdd9a80a0962cf5/src/Uniform2752MaskAverage.lean#L70-L92)
these are `avgKeys nu (original D)` and
`productFail L W (ρ,sk,x) = mask L (W ρ) (sk,x)`.
Use a common layout L, message type and coin type. Define
the payment and all the coin data component by component.
The [installed hypotheses](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a1341891cf472b8a9d489fd0acdd9a80a0962cf5/src/Uniform2752FinalPTopsAvg.lean#L42-L68)
still require Comparison at **each** key. The same applies
to the existential bills, the environments and any counter
bound where those are premises. Mixing different f at
fixed (sk,x) would not suffice.

In fact the product key has full support. Write u for
`unpackCoefficients ρ`. The two
[uniform choices](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754FinalDraw21.lean#L8-L16)
in [redraw](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754FinalRedraw21.lean#L9-L16)
give ρ probability `1 / (#layouts · #fibre(u))`. The image
contains u and its fibre contains ρ. The
[secret key](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Alias29ColumnReseed.lean#L14-L19)
and [source table](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Alias29ColumnContest.lean#L31-L36)
also have full support. This leaves no exceptional raw tables
to fill in, even though `NuBounds` only asks for ρ in the
support. Auxiliary coins may still have zero weight.

For [Laws](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/MomentKeyMass.lean#L40-L47) the denominator
bases are `2^19−1, 2^23−1, 2^28−1, 2^34−1` with orders
110,58,3,1 for the first four fields and 121,13,6 on the
last three projections. Average each fixed subset as in
[Failure law §5.1](Uniform2754WorkerThreeFailureScope.md#51-average-the-law-before-using-the-general-theorem).
The result retains the same denominators and orders by
[laws_avg](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a1341891cf472b8a9d489fd0acdd9a80a0962cf5/src/Uniform2752MaskAverage.lean#L42-L66).
The [refined combination](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Alias29ExternalRefined.lean#L92-L113)
uses `1 + 3·massBound` with
[massBound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Alias29ExternalRefined.lean#L68-L85) below
`2.407·10^−8` and the [unusable tail](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/MomentKeyMass.lean#L73-L95)
`2^−160`. The coarser strong tail `2^−24` is not the number
used by that combination.

Two ways to state the remaining global estimates are useful.
Use [β = 1+2^−80](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Rates.lean#L10) and
[ε = 17·2^−256 + 4·2^−272](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754FinalOuter.lean#L16).

1. With an amount that already includes the physical
   comparison, require `E gap ≤ q ε` and
   `actual ≤ F + β E amount`. With pay = amount − gap,
   pointwise amount ≤ pay + gap. This gives
   `actual ≤ F + β (E pay + q ε)`.
2. With the reader of §3 use pay = amount = Pₖ and gap
   zero. On unusable keys take Pₖ equal to the conditional
   probability of a complete paid win, at most one. Let aₖ
   denote that physical probability on all keys, including
   the fresh-coordinate averaging of §3.2. It suffices that

       actual ≤ F + β E aₖ,        E aₖ ≤ E Pₖ + q ε.              (5)

   For instance prove `E aₖ + E Cₖ ≤ E Pₖ + E Rₖ` and
   `E Rₖ ≤ E Cₖ + q ε` for finite nonnegative credits and
   residuals on the same experiment. See
   [Local reads §7.1](Uniform2754WorkerThreeLocalRead.md#71-using-a-mean-saving-across-keys).
   There is no positive part of the difference inside the
   mean. In this application (5) is a physical proof
   obligation, independent of the zero gap on reader prices.

All means in either route are **joint**. Use
[StoreUA](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPTopPoint36StoreUA.lean#L39-L67) with a general
key type for its pricing steps. In that version let
`s = 5713/4002`. The independent receipt inputs on its
specified tables are

    a + dd ≤ 21150,     dd ≤ 1150,
    s tableCost(qMeanSB) ≤ 40000/10^6,
    s tableCost(qFeeSB) + 30980811/151000000000000 ≤ a/10^6,
    s (largeBill(coreHeavy) + 92/10^6 + 2/10^16) ≤ dd/10^6,
    s tableCost(quoteDiagSB) ≤ (36/100 · 19573)/10^6.

The [ComparisonTrue version](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPTopsMask.lean#L212-L227)
also needs a legacy table and its separate total 21423.
The ratio s is to the 4002 reference point. The ratio of
the **two bare rates** in §2 is 5713/4379.

With the exact top premise of the general theorem use
`F = 2^−132`. For the all-message deletion of
[Issue log §§1–2](Uniform2754WorkerThreeIssueLog.md#2-passing-2-to-the-p-comparison)
use `F = 2^−128` **outside** β. In that case take the
[pinned witness](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2752FinalPWitnessUA.lean#L108-L125)
with auxiliary actual argument `β E amount`. Its top
inequality is immediate. Keep its three prices and law,
discard its bridge and apply the window estimate as in
that note. Use the bridge just proved above in
[mixed_horizon_fixed](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ee59c3774fe8a3ea57cfd8ec0505f49a867f544/src/Uniform2754FinalFixedLoss.lean#L28-L47),
which allows `0 ≤ F ≤ 2/2^127`. This yields the conditional
bound `actual ≤ Q/2^127`. There is no use of a separate
experiment bound at each ρ.

## 7. Reproduction

Run [the companion check](scripts/Uniform2754WorkerThreeMaskCosts.py)
from a checkout containing both pinned revisions. It checks
the seven pairs of statements, the numerical bounds and small finite
instances of the witness and averaging arguments. These
checks do not execute the signer or build Lean.
