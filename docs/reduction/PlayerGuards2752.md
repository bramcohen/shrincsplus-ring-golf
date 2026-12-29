# Full deep domain and successful signs at 2,752 bytes

This specifies the two specializations in
[Player inputs](PlayerInputs2752.md). The displayed signatures
are paper targets in the namespace and open declarations of
[CoupledDeepRule](../../src/Uniform2752CoupledDeepRule.lean)
and [PlayerPathKeepG](../../src/Uniform2752PlayerPathKeepG.lean).
Keep coupled_full. Use the strengthened guard SignSplitKG below
and a corresponding variant of pay_cases_keep_g. No new disjunct enters the sum.

## 1. Full domain

Set the concrete Deep field to `siteOK := fun _ _ => True`.
For a generic Δ the extra constructor certificate is

    def AllSites (Δ : Deep sz K) : Prop :=
      ∀ j i, Δ.siteOK j i

This leaves kind's degree checks intact. In particular a bad
degree is still out. Supply U and D at all in-range Loc, even
outside the physical width. Use one place-indexed width function
N on Wire.Position with values 16, 32, 64, computed from the
two profile indicators in [Lower inputs §2.1](Uniform2754WorkerThreeLowerInputs.md).
On positions outside the packed image use any of these widths,
no primitive sends, and the same deep sampling. Do not enlarge
the quarter or owner decoder. At the current
[coupled_full](../../src/Uniform2752CoupledRest.lean) interface
put the fixed frame replies in bg, as required by Background
for fams3. This implements the frame part of the abstract
partition in Player inputs without adding a fourth gate.

### Closure statements

Use the following predicates. Here `N : Uniform2754.Calls.Wire.Position → ℕ`,
`l : Loc`, and j,i,e denote its row, site and degree.

    Valid l := e ≤ Bottom.cap j
    Phys N l := i.val < min 2049 (N l.1 * 2^(j.val + 1))
    Full := fun l : Loc => True

Define `Closed (S A C : Loc → Prop) : Prop` by the conjunction
of the following rules, universally quantified over l. S is
the domain and A is the set of primitive deep sends of the
processed prefix. Write next l for the same location at e+1
in the strict subcap case, and kid l b for row j+1, site
Bottom.child i b, degree zero in the nonterminal case.
Use the same proof arguments for the subtypes as in kind.

    S l → Valid l → A l → C l
    S l → e < Bottom.cap j → C (next l) → C l
    S l → e = Bottom.cap j → j.val < 45 →
      C (kid l false) → C (kid l true) → C l

    def Close (S A : Loc → Prop) (l : Loc) : Prop :=
      ∀ C : Loc → Prop, Closed S A C → C l

Use C = Close S A for the rules by applying each rule in an
arbitrary closed set. The target signatures are

    phys_kid : ∀ l (h : l.2.1.val < 45) b,
      Phys N l → Phys N (kid l h b)
    close_restrict : ∀ (A : Loc → Prop) l, Phys N l →
      (Close Full A l ↔ Close (Phys N) A l)
    close_mono : ∀ (S A B : Loc → Prop), (∀ l, A l → B l) →
      ∀ l, Close S A l → Close S B l
    avail_spec : ∀ es l, Δ.avail es l = true ↔ Close Full (sends es) l

Here avail_spec is supplied by the concrete constructor using
classical decision, with sends es derived from processed lookups.
Quarter zavail is the same predicate at row-two zeros. Use its
actual restriction for the upper two rows and grants.

**Proof.** Before reduction, 2i+b is less than twice N(p)·2^(j+1).
Reduction only decreases it and makes it less than 2049. Unary
successors preserve Phys. Any full closed set satisfies the
restricted rules, giving restricted-to-full. Conversely for any
restricted closed C take C′ l = (Phys N l → C l). At a physical
conclusion all premises refer to physical locations by phys_kid
or unary preservation. Apply the restricted rule. At a
nonphysical conclusion the implication is vacuous. Hence C′
is full closed, proving the converse on physical l. For mono
every B-closed set is A-closed. This proof uses no height bound
on closure derivations. In particular it permits a nonphysical
parent to join two physical children.

### Installation and the new reads

Draw the full table in reverse row and degree order. At each
location place the prepared fibre word at gen, with the seed
exception of [Deep read §2.2](Uniform2754WorkerThreeDeepRead.md).
The location fields are disjoint by Bottom.test_layout. Given
the earlier draws the address is fixed. For each word in a
projection fibre of size d, the probability of choosing its
label times its conditional mass is (d/2^256)(1/d). Other
addresses there are independent uniform. Thus the added
conditional block law is the old background law. Physical
recursion uses only physical children. At unused positions
with a seed, exclude Gen from the exchange just as at every
other seed by [Nfree](../../src/Uniform2752CoupledService.lean).
At packed places **all** row-45 sites were already physical.

For the policy add the following classification before the
ordinary background fallback. Retain the existing precedence
for reserved slots, repeats and seed forms. Use the same
decoder as deepAt. The row takes the output degree.

    def deepRow (l : Loc) : Fin 14 :=
      if l.2.1.val = 45 ∧ l.2.2.2.val = 35 then 6
      else if l.2.1.val = 45 ∧ l.2.2.2.val = 34 then 7
      else if l.2.1.val = 45 ∧ l.2.2.2.val = 33 then 8
      else 2

    added_row : ∀ l, 16 ≤ N l.1 → ¬ Phys N l → deepRow l = 2
    added_rate : ∀ l, 16 ≤ N l.1 → ¬ Phys N l →
      actionTable2752 (deepRow l) =
        ⟨1, Uniform2754.Menu.m, Uniform2754.Menu.m⟩

Indeed j ≥ 7 implies 16·2^(j+1) ≥ 4096, so an added site has
j ≤ 6. Its unary source or either child zero and its output
all use C. In Lean it suffices to split on j = 45 for added_row
and normalize the constant power in that branch. For added_rate
rewrite and reduce [row 2](../../src/Uniform2752FinalPExtMeterRates.lean).
This statement concerns sites outside Phys. If adding whole
unpacked positions, use deepRow there at **every** valid degree,
including the special rows, with no physical verifier target
required on those positions.

The probabilistic obligations for each added nonseed first read
are the following. In the first inequality integrate over all
sources conditional on the status key k. In the second fix all
preparations and the strict slot prefix.

    Pr[added first missing-input hit at s | k]
      ≤ m · Pr[added first read with a missing input at s | k]
    Pr[added free mark at s | preparations, prefix]
      ≤ m · 1[added free first read at s]

For the first, partition by the chosen first missing μ. Fix all
independent sources except Uμ, including the tape. If chosen
in one run it was unavailable throughout the preceding prefix.
Vary Uμ. An earlier packet requiring μ skips before comparison.
A call producing μ cannot return its prescription since its
available sources would close μ. The same argument applies to
a quarter using μ. Every sign uses the extended grants and
cannot read μ without making it available thereafter. Thus
history, site, chosen slot and guess persist, even when the
child is physical. The maximum atom of C bounds this fibre by
m. Sum disjoint choices. For the second, the free flag and
target are fixed before the independent slot word. Projection
gives the same atom bound. A blank mark is also valid at an
unused site. There is one action per ask, with no new slots.
For whole extra positions use the same proof with the projection
of the selected source and output respectively, as in Deep read
§4.2. Seed forms remain in J and have no output mark.

## 2. The exact sign condition

Use the destination h throughout, including in Keep. Let the
section variables pg, sk, h, p, t, x, w, Keep, InputEvent,
FirstInactiveIssue, HigherUnavailable and n have the types in
[SignSplitK](../../src/Uniform2752PlayerPathKeep.lean).
Use these two intermediate targets.

    def Issues (pg : Programs sz) (sk : SecretKey) (h : Hash) : Prop :=
      ∀ m : Message, ∃ b : Signature sz,
        evalWithAnswerFn h (pg .sign (sk,m)) = some b

    issues_of_every (s : Submission) (sk : SecretKey) (h : Hash) :
      evalWithAnswerFn h (s.everyMessageSucceeds sk) = true →
      Issues (machinePrograms s) sk h

Apply [every_true_iff](../../src/EveryMessageUniv.lean) at m.
Unfold [honest](../../src/ShrincsGolf/Programs.lean) and evaluate
the binds at fixed h. Split on the output options of keygen
and sign. A missing key or missing signature returns success
false. In the remaining branch the witness is exactly the sign
output since [machinePrograms](../../src/Alias29ColumnContest.lean)
maps RunResult.output over the same run. No verifier inversion
or probability argument is required.

For the comparison use the following section abbreviations.
Active and Ready have type ℕ → Message → Signature sz → Prop.
They refer to the real issuing visit at that step and availability
of the higher data needed there. The actual service option is
evaluated **after** merging the current grant.

    z i := Run p t x i
    G := Keep ∧ 0 < w (real pg sk h p t n) ∧
         ¬ IGen sk p t x n ∧ ¬ ∃ j < n, InputEvent j
    AtSign i m b :=
      i < n ∧ real pg sk h p t i = z i ∧
      (∃ k es rel, z i = ((Raw.sign m k, es), rel)) ∧
      evalWithAnswerFn h (pg .sign (sk,m)) = some b
    Reply i m :=
      p.sign (z i).1.2 m (PublicRun.visible x ((p.machine t).merge (z i)))
    Inactive i := ∃ m b, AtSign i m b ∧ ¬ Active i m b

The following gives a direct implementable replacement for a
blanket successful-sign assumption. Bind i : ℕ, m : Message,
b : Signature sz. The displayed definitions abbreviate terms,
so all their section parameters can also be passed explicitly.

    signSplitKG_of_issues
      (ok : Keep → Issues pg sk h)
      (inactive : G → ∀ i, Inactive i → (∀ j < i, ¬ Inactive j) →
        FirstInactiveIssue)
      (missing : G → ∀ i m b, AtSign i m b → Active i m b →
        ¬ Ready i m b → HigherUnavailable)
      (payload : G → ∀ i m b, AtSign i m b → Active i m b →
        Ready i m b → Reply i m = some b) :
      SignSplitKG pg sk h p t x w Keep InputEvent
        FirstInactiveIssue HigherUnavailable n

**Proof.** Introduce the four guards and unpack RSign. Apply
ok to the witnessed message, obtaining b and hence AtSign.
If any Inactive exists choose the least index by Nat.find and
apply inactive with Nat.find_min. Otherwise the witness is
active. Split on Ready. The negative branch uses missing. In
the positive branch use payload. Rewrite the common state as
the exhibited sign command. In
[follow and Service.next](../../src/Uniform2754TransportBottomDriverService.lean)
both options are now some b, both continuations are k (some b),
both histories prepend the same issue, and both release maps
are [merge](../../src/Uniform2754TransportBottomDriverPublic.lean).
This contradicts Diff. There is no assumption of full agreement
through n in this argument.

If payload or missing needs absence of **earlier** inactive
issues, add `(∀ j < i, ¬ Inactive j) →` immediately after
AtSign in either premise. The same proof supplies it. If the
application needs agreement at every earlier index, recover it
from AtSign as follows. A state at a sign cannot have passed
through done, which is absorbing. Hence both walks have i
nonterminal transitions and exactly i entries in their equal
histories. The oldest j entries reconstruct the history at j.
Induct forward from t. The next entry fixes the argument to
the same continuation, and the release maps use the same offer.
This proves equality through i. In particular an earlier actual
inactive issue before this witness is included in Inactive by
taking its own returned bytes. The least such common index is
also the first on the real prefix.

### Concrete supply of the premises

* For pg = machinePrograms images2752, use the all-message
  conjunct of the retained experiment of
  [Issue log §1](Uniform2754WorkerThreeIssueLog.md) and
  issues_of_every for ok. If only G implies that conjunct,
  weaken ok to G → Issues pg sk h. The proof already has G.
  Keep the original unnormalized weight and the same destination
  table. Neither success on a different draw nor a marginal
  failure estimate supplies this implication.
* For inactive take the first actual inactive issuing visit
  within the retained budget. The preceding history argument
  gives the same public launch prefix. Its probability transfer
  is a separate obligation. For missing use precisely absence
  of a required higher record or cut on the common prefix.
  With full higher access Ready is true and missing is vacuous.
* For payload use the compatible masks, common argument token
  and posted lookup hypotheses of
  [Player inputs §4](PlayerInputs2752.md#4-signsplit).
  Earlier misses and bitmap skips exclude each prior opening.
  The final successful visit gives the first present opening,
  preserved on cache reuse. The newly granted lower cuts and
  available upper records give exactly the final writers, hence
  the same packed b. This remains a concrete signer proof
  obligation in Lean. Issues alone proves only presence.

Instantiate the split argument of the §3 variant pointwise
with this result. If Keep excludes no failed signs and no
success lemma is available, a different sufficient premise
is agreement of the two absent options on each guarded common
sign whose real result is none. Split on the real option first,
using that agreement to contradict Diff in the none branch.
One cannot infer that branch from active successful issues.

## 3. Payment with the fourth guard

The exact replacement for the split input is

    def SignSplitKG (pg : Programs sz) (sk : SecretKey) (h : Hash)
        (p : Service sz (K × Coord)) (t : Raw sz Bool)
        (x : K × Coord → Label) (w : RunState sz (K × Coord) → ℚ)
        (Keep : Prop) (InputEvent : ℕ → Prop)
        (FirstInactiveIssue HigherUnavailable : Prop) (n : ℕ) : Prop :=
      Keep → 0 < w (real pg sk h p t n) → ¬ IGen sk p t x n →
        (¬ ∃ j < n, InputEvent j) →
        RSign pg sk h p t x n → FirstInactiveIssue ∨ HigherUnavailable

Use this in a variant of
[pay_cases_keep_g](../../src/Uniform2752PlayerPathKeepG.lean)
with identical remaining parameters and conclusion. In its
pointwise proof move the entire `by_cases ig : IGen ...`
block, including the positive branch, immediately after
`rw [hI] at i` and before the RAsk and RSign cases. The
positive branch needs only wr, nonnegativity and the unit list
indicator obtained by rewriting g1 with hI. In the negative
branch call `split ω a s kp pos ig ie rs`. Retain ig for
agree_all and DescentK. No change to the final bound is needed.

For each sample let L i be the indexed event of coupled_full,
and A i the hidden upper chain first-read hit at that same
serviced suffix slot. Set

    InputEvent i := L i ∨ A i

For an unchanged service the adapter has signature

    coupled_widen (L E : ℕ → Prop) (n : ℕ) :
      (∀ i < n, L i → E i) →
      Coupled pg sk h p t x L n → Coupled pg sk h p t x E n

Indeed ¬E i implies ¬L i at the witness. If the upper rule
changes the service, first prove agreement for that service
off L and A. Widening does not transfer Coupled across a
change of oracle, path or answer rule. In particular a hidden
upper prescription skipped by the refined service must imply
A at its first read under the upper service law.

Use the guarded inclusion in
[Player inputs §4](PlayerInputs2752.md#from-an-earliest-inactive-issue-to-the-priced-event)
for the inactive premise of §2. It requires usability, counted
win, the launch budget and the common enlarged history. Include
usability in Keep on this summand and pay its complement once
in the outer comparison. For the upper exclusion use the actual
A on that history. At a prior seed hit use gen_list, hence the
fourth guard. Neither A nor the seed exclusion follows from
the three-family L alone.

Finally take InputEv to be the nonseed serviced input union
(or a subset), on the same slots. With D,Q,M,A denoting the
counts of deep nonseed, quarter, middle and upper hits, one has

    ind (InputEv ∨ ∃ i < n, InputEvent i) ≤ D + Q + M + A.

A witness on either side supplies one counted slot by
other_event_cases or the deep or upper definition. Overlap
costs nothing extra. Seeds enter only via IGen and its list
bound f·J after averaging, with J counting first form reads.
When using Machine reader's A₀ split it into deep and quarter
plus seed, replacing its seed contribution by this list
payment. Never add f·J to the full A₀ allowance. The j⋆
asks used for the launch charge have low byte 255, so even
though they also cost f they are outside J.
