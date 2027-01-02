# Reader opportunity transport and conditional counts (R.13.6.2.u4/u5)

This note refines `W2ReaderBounds2752.md` for the installed draw. It concerns
the opportunity classifier on `bramcohen/w2-reader-deep-opportunity`, the
installed menus in `ReaderInstalledOrdinary2752`, and the conditional law in
`ReaderMeasureProof2752.md` §5.2. The proofs below distinguish a charged
opportunity from its later equality hit. The last section records the
installed obligations that are **not** discharged by the pointwise arguments.

## 1. A transport relation that leaves the counted value free

Fix a suffix index `i` and two installed assignments `a,b`. Say their
*tested prefixes agree* when their runs have the same `Run ... i`, including
the same query `q`, history `es`, cache state and next action. The following
two relations refer only to the tested ask.

* `QuarterPre(a,b,q,es)` says `Q_a.decode q = Q_b.decode q = some r`,
  `Q_a.zeros r = Q_b.zeros r = (l₀,l₁)`, and both availability bits at
  `(es,l₀)` and `(es,l₁)` agree. It deliberately says nothing about
  `Q_a.Z l` or `Q_b.Z l`.
* `UnaryPre(a,b,q,es)` says `M_a.decode q = M_b.decode q = some r`,
  `M_a.kind r = M_b.kind r = .unary`,
  `M_a.selU r = M_b.selU r = some j`, and
  `hid_a es j ↔ hid_b es j`. It deliberately says nothing about
  `M_a.val j` or `M_b.val j`.

**Transport lemma.** On agreeing tested prefixes, `QuarterPre` implies
`Q_a.request zavail_a es r = Q_b.request zavail_b es r` and hence the same
quarter opportunity class. `UnaryPre` implies equality of
`hiddenRequest M_a hid_a es r` and `hiddenRequest M_b hid_b es r`, namely
`some (j,r.x)` when the common hidden test holds and `none` otherwise.
Neither conclusion requires equality of the counted labels.

The intended Lean interfaces, using W2's `QData.request` and
`hiddenRequest`, are:

```lean
theorem quarter_request_congr {sz : Sizes}
    (A B : QData) (va vb : History sz → Loc → Bool)
    (ea eb : History sz) (r : Ring)
    (zeros : A.zeros r = B.zeros r)
    (left : va ea (A.zeros r).1 = vb eb (B.zeros r).1)
    (right : va ea (A.zeros r).2 = vb eb (B.zeros r).2) :
    A.request va ea r = B.request vb eb r

theorem unary_hiddenRequest_congr {sz : Sizes} {V : Type}
    (A B : MData V) (ha hb : History sz → V → Prop)
    (ea eb : History sz) (r : Ring)
    (ka : A.kind r = .unary) (kb : B.kind r = .unary)
    (sel : A.selU r = B.selU r)
    (hidden : ∀ j, A.selU r = some j → (ha ea j ↔ hb eb j)) :
    hiddenRequest A ha ea r = hiddenRequest B hb eb r
```

Both are pointwise algebraic statements. The actual installed replacement
theorem must supply their hypotheses; they are not those replacement theorems.

*Proof.* Unfold `QData.request`. If the left bit is false, both requests are
`some (l₀,r.x)`; otherwise the right bit selects either `some (l₁,r.y)` or
`none` identically. For unary middle, unfold `selected` and then
`hiddenRequest`: the former is `some (j,r.x)` and the filter inspects exactly
`hid es j`. The query and operand agree because the tested runs agree. The
earlier priority tests in `opportunityKind` also agree when the installed
deep decoder and shape exclusions are retained; a quarter query cannot be
both deep and quarter by the packet shape law, while `Physical.separate`
excludes quarter and middle. ∎

This relation is strictly weaker than `SameSlot` in
`Uniform2752NonceFields.lean`: that structure equates `M.val j`, so using it
to prove a conditional hit count would already freeze the variable being
counted. `Uniform2752ReaderMiddleSide.hiddenRequest_congr` has the right
request conclusion but more global hypotheses than `UnaryPre` needs.

## 2. Exact hit predicates after transport

Within a `QuarterPre` class, let `l` and `y` be the common request if it is
nonempty. Then

`Q.Hit zavail es r ↔ Q.Z l = y`.

The forward implication is `QData.hit_iff_request`; the reverse follows by
its converse with `request = some (l,y)`. If the request is empty, `Q.Hit` is
false. This holds for either missing side, including a left missing side
when the right is also missing. The left-first rule prevents two charges.

Within a `UnaryPre` class with a nonempty hidden request, the unary clause
of `MData.Hit` reduces to

`M.Hit hid es r ↔ M.val j = r.x`.

If the hidden request is empty, the unary hit is false. Thus the *charged
opportunity* is the pre-hit request `some (j,r.x)`; the *hit* additionally
tests equality with the varied label. A hit-dependent `r6Kind` cannot replace
this request: its middle charge vanishes at every miss.

## 3. A finite weighted conditional counting lemma

Let `F` be a finite class of installed assignments with nonnegative weights
`w(a)`. Suppose the pre-hit request is constant and nonempty on `F`, with
selected coordinate `c` and submitted operand `y`. Let `L(a)` be its actual
label. Assume the conditional atom bound

`Σ_{a∈F, L(a)=y} w(a) ≤ ρ · Σ_{a∈F} w(a)`.

If every hit in `F` implies `L(a)=y`, then

`Σ_{a∈F} w(a)·1[hit(a)] ≤ ρ · Σ_{a∈F} w(a)·1[opportunity(a)]`.

*Proof.* Opportunity is true throughout `F`, so the right side is
`ρ Σ_F w`. Nonnegativity bounds the hit sum by the selected atom sum.
Empty-request classes contribute zero on both sides. Sum over the partition
by retained context, suffix index, decoded ring, selected coordinate and
submitted operand. No uniformity of weights or equal fibre sizes is needed.
∎

For quarter zeros, use the projected deep-word atom bound at the selected
row-two zero, `ρ = rateC` (or the compatible deep price). For unary middle,
fix all other active menu labels and the projected symbolic record `τ_p`.
The eligible set is `A₁₂₉ \ E_j(τ_p)` with `|E_j| ≤ 24` and base atom
mass at most `m`. If the unconditioned mass factor for the retained context
is `a₀`, then the selected atom is at most `a₀ m`, while the whole class has
mass `a₀(1-ν(E_j)) ≥ a₀(1-24m)`. Hence

`ρ = m/(1-24m) = readerGamma`.

The denominator is positive by the menu law. This is the precise point
where `ReaderMeasureProof2752.md` §5.2's projected product law is needed.
The atom assertion must hold **after conditioning on the tested prefix and
request**. An unconditional marginal does not suffice: if a uniform bit
`L` is disclosed by the request `y=L`, the hit has probability one on every
request class even though each unconditional atom has probability one half.

## 4. Combining deep, guard, and quarter opportunities once

For each tested ask, `opportunityKind` is an `Option LiveKind`, so it carries
at most one charge. Deep decoding is tried first; its missing input maps to
`deepInputKind`, which selects `.low` at row 45 degree 35, `.guard` at row 45
degree 34, and `.deep` elsewhere. Only when deep decoding fails is quarter
decoding tried; its first missing zero maps to `.deep`. The deep and quarter
packet shapes are disjoint on installed gates, so a deep hit cannot lose its
charge to quarter priority. The quarter left-first request likewise forbids
charging both row-two children of one packet.

Partition the hit sum by the first successful decoder, then by the selected
location and retained context. Apply §3 with the corresponding price on
each part. A single pointwise `opportunityKind` indicator then majorizes
the combined deep/guard/quarter weighted hit sum. Since the sets are
disjoint, this yields the `eD` charge without a factor of two or a second
fee at a quarter ask. This `eD` statement uses the opportunity-based
`liveH0 (opportunityKind ...)`, not the old hit-dependent `installedH0`
formed from `r6Kind`. The row fee bound follows from
`opportunity_eligible_ask` plus the installed row-7 paid-ask comparison;
it does not follow from the definition of `opportunityKind` alone.

## 5. Actual installed replay obligations

The transport and count lemmas above are conditional. To apply them to the
actual installed draw, a replacement operation for the selected label must
produce a closed weighted class of **usable installed assignments** while
preserving the pre-hit fields. For quarter, the assignment changes
`Menu.Q.Z = U S h` and potentially `h`, the seed/table placement and the
release test. For unary middle, it can change `visits.val`, but also
`visits.selected`, `active` and `hidden`. Thus equality of the tested prefix
or hidden predicate cannot be inferred from equality of the query alone.

A sufficient replay induction is: preserve the normalized paid base, the
seed and table relocation relation, salt replies of every earlier issue,
and each earlier sign payload; prove every earlier read of the changed
input returns the fixed fallback while unavailable; prove every earlier
read of its *output* also returns the fallback using unary or two-child
grant closure. At the tested step, preservation of the resulting history
gives identical `zavail`/`hid`; retention of the packet site gives the same
`Q.decode`/`M.decode`; retention of `visits.selected (nextSlot r)` gives
the unary selector. The selected value remains free. These are exactly the
premises of §1 and make §3's conditioning legitimate.

The current source supplies pieces (`ReaderInstalledGrant.available`,
`Uniform2752NoncePicked.selectUnary`,
`Uniform2752ReaderMiddleSide.hiddenRequest_congr`, the inverse placement
and word laws cited in `W2ReaderBounds2752.md`). It does not yet supply a
single actual installed replacement-and-replay theorem with the conditional
mass law. The counterexample in §3 shows why omitting that step would be
unsound. This note therefore establishes the paper reduction and identifies
the exact missing installed witness; it does not claim R.13.6.2.u4/u5 are
closed on the current source.

### 5.1 Salt-snapshot lemma for the actual installed release

`ReaderInstalledGrant.tickets pt h es p` reads the hash only at
`Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt sig)` for an issue event
`Event.issue m (some sig)` in `es`. Therefore, if two installed hashes
agree at each such query for the fixed history, their ticket sets are equal
for every place `p`. With the same `pt`, `profile` and `cap`, unfolding
`available` gives identical release bits at every location. This is a
finite-history, *past-only* condition: it imposes no equality at a future
salt query and no equality on the varied hidden word. Its proof is set
extensionality on tickets, followed by substitution in `available`.

The intended Lean interface is:

```lean
theorem tickets_congr (pt : Point) (h g : Hash)
    (es : History CappedWriter.size)
    (same : ∀ m sig, Event.issue m (some sig) ∈ es →
      h (Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt sig)) =
      g (Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt sig)))
    (p : P) : tickets pt h es p = tickets pt g es p

theorem available_congr (pt : Point) (h g : Hash)
    (k : P → Fin 3) (A : ℕ → ℕ) (es : History CappedWriter.size)
    (same : ∀ m sig, Event.issue m (some sig) ∈ es →
      h (Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt sig)) =
      g (Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt sig)))
    (l : Loc) : available pt h k A es l = available pt g k A es l
```

For a replay induction, apply this at every earlier history. Equality of
the entire earlier issue-event list is necessary to reuse the same
`same` premise; the lemma does not assert that changing the installed
assignment automatically preserves those events.

The same ticket equality preserves `grantHide k A g es x` at **every** slot
`x`, because `grantHide` also invokes `Grant` only through the ticket set.
This gives the unary hidden-test component of `UnaryPre` on the installed
`grantSource`, under the fixed-history and salt-snapshot hypotheses. It is
stronger in time precision than the existing `grantHideEq`, which assumes
agreement of two hashes at every message query, including future ones.

```lean
theorem grantHide_congr_at (k : P → Fin 3) (A : ℕ → ℕ)
    (g h : Hash) (es : History CappedWriter.size)
    (same : ∀ m sig, Event.issue m (some sig) ∈ es →
      g (Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt sig)) =
      h (Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt sig))) :
    grantHide k A g es = grantHide k A h es
```

The selector part has a different dependency. In the concrete supplier,
`Cache.selected s` returns the slot identity `some (some ⟨s,validSlot⟩)`
whenever `VariableSlot s` and `Cache.valid s` hold. It does not inspect the
chosen label beyond the validity test. Hence two changed caches with the
same structural slot and *both valid* have the same unary selected source,
even when their `chosen s` values differ. The replacement relation must
prove validity at both endpoints; `Cache.valid` includes membership of the
chosen value in the current label list, so it cannot be silently omitted.

```lean
theorem Cache.selected_eq_of_valid (c d : Cache) (s : Slot)
    (variable : VariableSlot s) (hc : c.valid s) (hd : d.valid s) :
    c.selected s = d.selected s
```

For the ordered installed cache, `Count.Ordered.chosenMem` supplies the
chosen-label membership when `R p = some snapshot`, `snapshot.Covered`, and
the structural `Block.decode p s` succeeds. Together with activity at `p`,
it supplies `Cache.valid s` on each side, so the preceding theorem applies
without equating the two chosen values. The existing
`SignedRow.TraceData.hidden` and `MenuMatch.slot` compare **other** places
`r ≠ p`; they cannot be instantiated for the varied owner `p`. The target
owner therefore needs the salt-snapshot hidden-test argument above and a
separate covered-slot proof. Using an away-owner congruence at `p` would
freeze the very label being counted.

### 5.2 Ordered cache selector theorem at the varied owner

Let `R,L` and `R',L'` be two installed ordered table/vector assignments.
Fix an owner `p` and a structural slot `s` for which
`Block.decode p s = some column` in both assignments (the decoder depends
only on `p,s`). Suppose each assigned snapshot at `p` is covered and each
ordered cache is active at `p`. `Count.Ordered.chosenMem` gives, on both
sides, a chosen label in the corresponding current label list. The
structural decoder implies `VariableSlot s`; owner activity plus the
chosen membership gives `Cache.valid s`. Apply
`Cache.selected_eq_of_valid`: the selected source is identical even though
the two chosen labels, label lists and actual packet replies may differ.

This is an owner-local theorem: it does not invoke `TraceData.hidden` or
`MenuMatch`, whose hypotheses exclude the varied owner. The remaining
request transport needs the tested prefix and salt-snapshot agreement from
§5.1, plus unary packet decoding at the common query. The conditional
mass law still needs the closed replacement class described in §3.

The intended Lean theorem is `Count.Ordered.selected_eq_at_covered`, with
inputs `R,L,R',L'`, arbitrary read functions on each side, `activeA`,
`activeB`, `R p = some a`, `R' p = some b`, `a.Covered`, `b.Covered`,
`s.p = widen (packed p)` and `Block.decode p s = some c`; its conclusion is
`(cache R L one two).selected s =
 (cache R' L' one' two').selected s`.
