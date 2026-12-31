# A decoder from a single forward ticket space

This supplies the finite construction for 4.7.5.2.2 on the fresh
alternative in ReaderJointAssembly2752 §6. The same decoder can
precede the old-ticket permutation. Use the existing Tickets of
SignLogInstalledGridPool2752:22–63 at 339386afd1. One finite
equivalence will preserve the physical projections and retain
the index inside each decoded fibre.

## 1. Uniform base and ordinary table

Let B be the **product of ticket types** for raw and private
choices, in that order. Let H be Tables D. Set Y = B × H.
Retain these ticket indices in X, the finite forward experiment
including the full ordinary background and all decorations
through the starts and frame, dummy draws included. Sample raw
and private tickets uniformly. If their values have multiple
representatives, retaining only the values does not generally
give a uniform base. Two tickets giving one value and one
giving a second would produce masses 2/3 and 1/3.

Keep the source leaf z : Z itself as an earlier field of X.
Include the source key, original table and raw and private
indices at the corresponding stages of the forward law. Take
μ to be this rational probability and proj x to be the two
ticket indices and the ordinary table at x. The precise input
is that for each y the mass of proj = y is 1/card Y. In
ReaderPoolLaw2752 §2, conditional on the two tickets, each h
has probability (2^256)^(−card D). The number of tables is
(2^256)^(card D) by cardinalities of function spaces and
BitVec. Multiplication by the uniform ticket probability gives
the input. This is where the physical record and frame
integration hypotheses enter. A uniform table marginal alone
would fail, for example with two fair bits constrained to agree.

## 2. Equivalence without conditional intervals

In the namespace and opens of SignLogInstalledGridPool2752 use

~~~lean
theorem forward_tickets {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty Y] (μ : X → ℚ) (proj : X → Y)
    (nn : ∀ x, 0 ≤ μ x) (one : ∑ x, μ x = 1)
    (uniform : ∀ y, (∑ x, μ x * (if proj x = y then 1 else 0)) =
      1 / (Fintype.card Y : ℚ)) :
    ∃ n : ℕ, 0 < n ∧ ∃ e : Y × Fin n ≃ Tickets μ,
      (∀ u, proj (e u).1 = u.1) ∧
      ∀ x, (Fintype.card {u // (e u).1 = x} : ℚ) =
        (Fintype.card (Y × Fin n) : ℚ) * μ x
~~~

Write L = Tickets μ and c t = proj t.1. For each y put
L_y = {t : L // c t = y}. By tickets_mean on the indicator of
proj = y and the hypothesis uniform,

    card L_y / card L = 1 / card Y

in ℚ. Here the expectation is the uniform sum divided by card L,
and the indicator sum is card L_y by filtering. Both denominators
are positive by tickets_pos and Nonempty Y. Hence all fibres
have equal positive cardinality, including those over ordinary
tables that never occur on any usable branch. Choose y₀ once,
n = card L_y₀, and for each y choose a cardinality equivalence
e_y : Fin n ≃ L_y. Send (y,i) to the underlying ticket of e_y i.
The inverse sends t to (c t, e_(c t).symm ⟨t,rfl⟩). For the
composite at (y,i) eliminate the equality c (e_y i).val = y
before using the inverse law, with subtype extensionality for
the proof field. Equivalently factor through the dependent
sum of the L_y and use its fibre equivalence. This proves
bijectivity and the projection condition simultaneously.

For x fixed transport its fibre by e to {t : L // t.1 = x}.
The latter is equivalent to Fin (copies μ x) by inserting x
and eliminating the first-coordinate equality. Use copies_cast,
tickets_card and card_congr e. This proves the second conjunct.
No evaluation of the enormous natural scale is required. A ticket
at x implies positive mass by its finite index and copies_cast.

## 3. Which tests transport

For an observation f on Y × Fin n, reindex by e to obtain

    ∑ u f u = ∑ x ∑ i : Fin (copies μ x), f (e.symm ⟨x,i⟩).

There is no constancy requirement in this identity. For an
observation of the form g ((e u).1) u.1, the projection equation
makes each inner value g x (proj x). Sum i to get scale μ times
the μ-weighted sum of g. This step is invalid if f inspects the
residual index. Keep the inner sum for such a test. Independent
prefix and suffix tapes are extra factors held fixed throughout
these identities. In particular the projection identifies
literal ordinary, private and raw inputs at the same index.

## 4. Source leaf with decorations and on actual rows

The extra premise on μ for this application is the forward
generative order. At the source stage use the leaf distribution
T.p including failed records. Every subsequent decoration has
a conditional probability of total one for each existing prefix,
including a unit choice when the decoration is inactive.
Keep the old leaf through each extension. Then

~~~lean
theorem forward_leaf {X Y Z A : Type} [Fintype X] [Fintype Y]
    [Fintype A] (μ : X → ℚ) (leaf : X → Z) (p : Z → ℚ)
    (dec : Y → X)
    (mass : ∀ x, (Fintype.card {y // dec y = x} : ℚ) =
      (Fintype.card Y : ℚ) * μ x)
    (marg : ∀ z, (∑ x, μ x * (if leaf x = z then 1 else 0)) = p z)
    (z : Z) :
    (Fintype.card {r : Y × A // leaf (dec r.1) = z} : ℚ) =
      (Fintype.card (Y × A) : ℚ) * p z
~~~

Here Y in forward_leaf is instantiated by the **whole** Y × Fin n
of forward_tickets, with dec u = (e u).1. Prove marg by starting
with the indicator of z at the leaf and successively summing out
the final decoration. For each prefix pull its mass and fixed
indicator outside the inner sum and use total one. For varying
types expand Fintype.sum_sigma. Repetition ends at T.p z by
the single surviving leaf indicator. This is refine_mass of
ReaderJointAssembly2752 §1 with the key replaced by the retained
leaf. At no point group distinct leaves by their keys.
To prove forward_leaf, count the indicator over Y × A. The
A sum gives card A. Split the Y sum into fibres of dec, then
substitute mass, factor card Y and apply marg. The product
cardinality completes the proof.

Set R = Fin n × Prefix. By Population at lines 111–113 and
Rows in SignLogInstalledGridTemplate2752, the concrete tuple

    (old, raw, h, private, index, prefix)

reorders to (((raw,private),h),index) paired with (old,prefix).
Its inverse reinstates exactly the displayed fields. Take A
to be the latter pair type in forward_leaf and transfer the
cardinality by this reordering. This gives the law of
decoded_live_key for the exact Rows type, including on dummy
draws. Use the same leaf for the member predicate and selected
tag. The unused old ticket appears on both sides of the law.
No equality to the old ready predicate follows. The expanded
swap table and spare are introduced later, after defining
the fresh members and their free sets. This avoids a dependence
of n on the size of the carrier that uses it.

The result is conditional on the uniform joint background
identity and the normalized forward draw. It changes no rate
or resource allowance. The placement, Room, lookup and source
comparisons still require their original physical witnesses.
