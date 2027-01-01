# Full fresh signer price on live cut fibers

RL-02 asks for the full fresh part of the `price_of_sheet` premise
in `Uniform2752CertificatePrice`. For a fixed message on the concrete
keyed trace, the endpoint is

```lean
part sheet15Flow t i j .fresh ≤
  sheet15Flow.gain 2 * t.inner i j 2 + weight t i j * sheet15Flow.loss 2 j
```

Here `t = msgTrace sub sk (keyedView tree0 top) (keyedView mark0 top) m inner`,
with `inner = sheetInner sheet15Flow fee live` at its concrete fee and live
functions. This is the trace obtained by applying the certificate's
`sheet_trace` with `p = sheet15Flow` to the corresponding raw trace.

## The fiber lemma

In the signature of `fresh_of_fibers` in `SignLogCapMomentStageLaws2752`,
replace only its `hinv` binder by

```lean
    (hinv : ∀ c, (∃ h, τ h = c ∧ t.live i h = some j) →
      ∀ h a, τ h = c ↔ τ (Function.update h (q₀ c) a) = c)
```

Call this version `fresh_of_live_fibers` and keep the old theorem
as its wrapper. This weakening suffices because the proof of
`fresh_of_fibers` calls `fiber_fresh_le` only in the branch
`hne : ∃ h, τ h = c ∧ t.live i h = some j`. Pass `hinv c hne`
at that occurrence. In the other branch both masked expectations
vanish by the lack of a live table of level `j` in the class.
The old theorem applies the generalized result with the same
invariance on every class.

## The concrete specialization

Use the finite key `K D` and the class map `τ = kap sk top m tree0 mark0 i`
of `SignLogCapMomentCutClass2752`. Use `q0C`, `b0C`, `markC`
and `fsC` at that cut for its class coordinates and metadata.
Given the scan coverage `hD`, the on-live-class update law at `q0C`,
and the following width bound, specialize `fresh_of_live_fibers`.

```lean
∀ c (w : Width), (∃ g, τ g = c ∧ t.live i g = some j) →
  (𝔼 g : D → BitVec 256, if τ g = c then
    (if t.live i g = some j ∧ t.kind i g = .fresh ∧
        widthAt sub sk (keyedView tree0 top) (keyedView mark0 top) i (m, g) = w
     then quote sheet15Flow t (i + 1) g else 0) else 0) ≤
  (blockRate BUDGET_SIGN ^ b₀ c * (rate15 : ℝ) *
    (freshSlope j * zWidth w + freshOffset j)) *
    (𝔼 g : D → BitVec 256,
      if τ g = c ∧ Uniform2752.PhysSelect.kind (mk c) (fs c) (g (q₀ c)) = .fresh w
      then (1 : ℝ) else 0)
```

`cut_hconst` and `cut_hb` give live-level and fee constancy from
the class key. The concrete update law follows from `cut_hinv`
where its unread-on-live and key-read hypotheses are supplied.
`widthRho_sum` gives total width mass one.
`freshAff_nonneg` and the positive rate allow multiplication
of the per-width probability inequalities. `sheet15Flow_hinner`
identifies the resulting weighted affine mean with the certificate's
gain and loss expression. Every concrete fresh table belongs to
exactly one width, so summing the width inequalities covers the
whole fresh part. Summing over the disjoint cut classes gives the
displayed global bound.

## Remaining inputs

The width inequality must be proved on the same live cut key.
`hfresh_w_concrete` currently states its width theorem on the
revealed union `transcript`. The cut key records time, the two
views and the seed separately. An inequality on the union class
does not restrict to a finer class merely by finite partitioning.
The general stage theorem `hfresh_w_of_stages` accepts the cut key
as its outer `τ` and proves the displayed width premise given
its four stage estimates and fee and stopping premises there.
The actual refined stage estimates and live unread input remain
separate obligations. The wrapper does not assume those obligations
hold merely because one cut has a live witness.
