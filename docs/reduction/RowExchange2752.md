# Transfer of the retained score by a masked mean

Use the files on `bramcohen/astra-w22-nonce` at `0254befc1`.
Take the opens and namespace of ReaderMeasureDestination2752.
The following avoids constructing a permutation of whole rows for
the final score comparison. The coin and mask used inside the exchange
must be functions of the fine index.

## The mean identity

```lean
variable {d : Draw} {V : Type} (m : Common d V) (n : ℕ)

theorem table_mean (G : m.book.space.Fine → (Query → Ans) → ℚ) :
    gridMean (fun ω a s =>
      G (m.book.space.cell n ω (a,s)).1 (m.physical n ω a s)) =
    gridMean (fun ω a s =>
      G (m.book.space.cell n ω (a,s)).1 (m.atCell n ω a s).T)
```

Apply Common.physical_mean to G. Apply Space.mean in reverse to the
function b ↦ G b.1 (m.book.table n b). The two right sides are identical.
For the remaining equality unfold atCell, Book.gate and Site.gate.
The T field is fillFree of the same outside function and the same free
word assignment as Book.table. This is definitional equality.

For the following statement let the variables be as above, including
the finite row instance.

```lean
theorem table_mean_off
    (live : m.book.space.Fine → Prop)
    (G : m.book.space.Fine → (Query → Ans) → ℚ)
    (off : m.Rows n → Fin (2^128) → Fin (2^128) → ℚ) :
    gridMean (fun ω a s =>
      let i := (m.book.space.cell n ω (a,s)).1
      if live i then G i (m.physical n ω a s) else off ω a s) =
    gridMean (fun ω a s =>
      let i := (m.book.space.cell n ω (a,s)).1
      if live i then G i (m.atCell n ω a s).T else off ω a s)
```

Apply table_mean with reward fun i T => if live i then G i T else 0.
At each index add the same function if live i then 0 else off ω a s.
Splitting on live proves the two pointwise decompositions. Linearity
follows by expanding [gridMean](../../src/Uniform2752ReaderGridTop.lean)
and applying sum_add_distrib three times and add_div. In particular
the off term may depend on the entire row, including its actual tape.

## Choice of the installed trial

Use the variables and opens of ReaderInstalledTrial2752 in its
Installed namespace.

```lean
theorem trial_keep_score (z : Ω × Half × Half) :
    (trial a Q B inside pk kept z).Keep ↔ B.keep a Q z.1 z.2.1 z.2.2

theorem trial_score (z : Ω × Half × Half) :
    (trial a Q B inside pk kept z).X = B.score a Q z.1 z.2.1 z.2.2
```

Unfold Trial.Keep and Draw.keep. For y = B.lastTable z.1 z.2.1 z.2.2
the restriction of extend D ∅ y to D is y by funext and dif_pos on
each argument's membership proof. Rewrite this only in failed.
For the second conjunct unfold counted, programs and wins. To equate
the two continuations, unfold Uniform2754.Compiler.after and InstallGame.after.
Use congruence at the keygen bind and split on its optional result.
The failure branches return false. On success use congruence at the
interact bind and destruct its pair into final and log. Unfold
Uniform2754.Compiler.resolve and split on final. Both continuations return
false on none. On some they perform the same checkForgery and return
the same conjunction with decide log.WithinLifetime. Apply congruence
of count and execute to this continuation equality. The same
extended hash, coins, adversary, secret and counter zero occur on
both sides. This proves trial_keep_score, including at fallback rows.
For trial_score use Draw.score_eq, Trial.X and propositional extensionality.
This uses the actual trial constructor. OnDraw alone does not specify
the adversary, the coin field or even equality of the two domains.

## Transfer on the reference rows

Let m = f.direct.pad.common from [FactoryRows](FactoryRows2752.md)
and n = Q − 6. Form B in SignLogInstalledGridDraw2752 by restricting
the five grid functions of [RowGate](RowGate2752.md) to usable rows.
Use the same mask as discarded. Use B.coins ω = c ω.1.1 for a fixed
function c on the base draw. Take any common fallback. Put X = B.score
a Q. Let Y be the same function using B.before in place of B.lastTable.

Apply table_mean_off with the following arguments.

* At fine index i use the usability predicate on decisions of
  (Root.key coin tree i.1).2.2 with the same hb and normalized C.
* Use G i T = paidWin a Q D (key i.2.1.1 i.2.1.2) (fun q => T q.val)
  (c i.1).
* Use off ω a₁ s = paidWin a Q D (key a₁ s) (B.fallback ω a₁ s)
  (B.coins ω).

Space.location identifies i.1 with ω.1.1 and i.2.1 with (a₁,s).
By exteriorMask the mask ignores the suffix tape. On usable rows
B.oracle reduces to m.physical at the underlying row by the pointwise
grid definitions. On the other rows both tables use the same fallback.
Hence gridMean X = gridMean Y. This argument would not justify a
usability predicate depending arbitrarily on the exchanged tape.

Assume the exact before-table mixture pm of Draw.prepare at every
column, logDomain a ⊆ D, completeness and the everyMessageSucceeds
footprint coverage. In SignLogInstalledGridMean2752 build
Preparation a Q D σ sites Y with both source and target B.before,
coin B.coins, mixture pm, exchange the identity permutation at every
column and path le_rfl. Preparation.transfer yields the bound on
logWin with one FAILURE and gridMean Y. Rewrite by the preceding
identity. This proves the transfer binder for the same X used by
trial_score without requiring a pointwise bound of the last score
by the before score. The before mixture, coin choice, common physical
service, coverage and completeness are still required. No exchange
claim is made for the distribution of a whole vector of columns.
