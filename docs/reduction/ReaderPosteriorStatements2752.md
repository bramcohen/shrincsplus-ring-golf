# R.13.2.2 posterior kernel statements

Paper reference [Carbon3PosteriorKernelR13.md](https://github.com/bramcohen/shrincsplus-ring-golf/blob/0193e4ac5180e53bf8e4e516ba66f74c4f89282c/docs/reduction/Carbon3PosteriorKernelR13.md),
Stage 2 §§5.1–5.5. The statements below are a transcription
interface. This branch is based on main at 0b4d812b83. The Lean
declarations from R.13.2.1 used in the signatures are on
integration-0101 at 752b4c1cab. No proof is added here.

## Common types and definitions

The public inputs are `a : Adversary SignerLog.sub.sizes`, `Q : ℕ`
and `input : ShrincsGolf.Input legacy2752.sizes .sign`. Use the
same signing input as the rest of the installed population. The
following abbreviations describe the scope of each statement.

```lean
D := PopulationScope.domain a Q
hb := PopulationScope.bank a Q
book := fun r (_ : isQuarter r) => hb (Bank.included (q := ringQuery r) rfl)
C := paidBase hb input
F := LogRows.failure hb C
M := (Finset.univ : Finset (Salt × Message)).image (fun rm => msg rm.1 rm.2)
X := (Loc → BitVec 256) × (Message → BitVec 256) × SecretKey ×
  (↥M → BitVec 256) × Option FibTab
```

The definition of paidBase is on the normalized branch in
Uniform2752NoncePaidBase. This corrects the paper's application of
paidFocusedCalls to bank inclusion. Use the raw/secret-constant
functions `fun _ _ => Ut₀ hb C` and its Us₀, Ub₀, Uo₀ variants
when forming tagInputs2752. These agree with LogRows.failure, and
LogRows.at_key identifies the failure at each forward key with
LogRows.decisions hb C of its table.

Use the paper's cleanTab, spliceMsg and carryOf in the following
definitions. The intended concrete carryOf uses the normalized scan
on the cleaned table and a carry constructor for its result.
The constructor referred to as carryOfTop needs a supplied Lean
definition and a paper statement of its valid scan scope. Passing a
carry and its alignment law as hypotheses would leave the concrete
leaf open.

For `r : RawTable`, `h : Tables D` and `x : X` define
`shifted := phiShift D book x.1 h`,
`f := LogRows.decisions hb C shifted`,
`dec := decoderP point2752 (quietScan (carryOf r shifted)) f`.
Define `msgWords h rm := h ⟨msg rm.1 rm.2, PopulationScope.messages a Q rm.1 rm.2⟩`.
Let `auxWt` be the inverse of the rational cardinality of the first
four factors of X. Define the following operations.

```lean
unifFiberWt (dec : BitVec 256 → Option Answer) (o : Option Answer)
    (w : BitVec 256) : ℚ
sfWeight (dec : BitVec 256 → Option Answer) (fib : FibTab) : ℚ
posteriorWt (dec : BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256) (fib : FibTab) : ℚ
ker (r : RawTable) (h : Tables D) (x : X) : ℚ
```

unifFiberWt uses reciprocal fiber size on a nonempty fiber and
uniform word mass on an empty fiber. sfWeight is the product of
those weights over `(Salt × Message) × Option Answer`.
posteriorWt pins each observed entry to its actual word and uses
unifFiberWt on the other entries. In ker multiply auxWt by the
following mass. If usable f and `x.2.2.2.2 = some fib), use
`posteriorWt dec (msgWords h) fib`. If unusable f and the optional
fiber is none, use one. Use zero in the other two cases.

## Normalization, decoder and congruence

```lean
theorem unifFiberWt_nonneg (dec : BitVec 256 → Option Answer)
    (o : Option Answer) (w : BitVec 256) :
    0 ≤ unifFiberWt dec o w

theorem unifFiberWt_sum_one (dec : BitVec 256 → Option Answer)
    (o : Option Answer) :
    (∑ w : BitVec 256, unifFiberWt dec o w) = 1

theorem sfWeight_sum_one (dec : BitVec 256 → Option Answer) :
    (∑ fib : FibTab, sfWeight dec fib) = 1

theorem posteriorWt_sum_one (dec : BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256) :
    (∑ fib : FibTab, posteriorWt dec words fib) = 1

theorem ker_nonneg (r : RawTable) (h : Tables D) (x : X) :
    0 ≤ ker r h x

theorem ker_sum_one (r : RawTable) (h : Tables D) :
    (∑ x : X, ker r h x) = 1

theorem ker_seed_salt_mass (r : RawTable) (h : Tables D)
    (S : Loc → BitVec 256) (salt : Message → BitVec 256) :
    (∑ x : SecretKey × (↥M → BitVec 256) × Option FibTab,
      ker r h (S, salt, x.1, x.2.1, x.2.2)) =
      ((Fintype.card (Loc → BitVec 256) : ℚ) *
       (Fintype.card (Message → BitVec 256) : ℚ))⁻¹

def dk : DecodedKernel ker := mkDecodedKernel ker ker_nonneg ker_sum_one

theorem decoded_seed_card (r : RawTable) (h : Tables D)
    (S : Loc → BitVec 256) :
    (Fintype.card {s : Fin dk.N // (dk.dec r h s).1 = S} : ℚ) =
      (dk.N : ℚ) / Fintype.card (Loc → BitVec 256)

theorem ker_congr_of_preserved (r : RawTable) (h g : Tables D) (x : X)
    (decisions_eq : LogRows.decisions hb C (phiShift D book x.1 g) =
      LogRows.decisions hb C (phiShift D book x.1 h))
    (carry_eq : carryOf r g = carryOf r h)
    (msg_eq : msgWords g = msgWords h) :
    ker r g x = ker r h x
```

The two-coordinate mass statement stops the paper's seed marginal
sum before summing salt, as required by ReaderColumnInputs2752.
It adds no independence hypothesis. For the decoder statement,
sum dk.count over all decoded outputs with the specified seed.
The congruence uses carryOf's cleanTab factorization. A concrete
proof of carry_eq under the free-mask overlay belongs to R.14.1.

## Fresh rows and exact counts

Define sel on each forward live leaf as prodDraw of the positive
coin-ticket draw and the positive sfWeight draw at its decoder.
Write `T := (tagInputs2752 … hb C sel).T` with the four row
functions above. Let `R := Fin dk.N`,
`RP := Tp (min 4 (Q - 2)) × R`,
`Base := Tickets (rawMass unpackCoefficients) × Tickets (coinSample a).law.wt`.
Let `decZero h := decide (usable (LogRows.decisions hb C h))`
and `tableCount l := Fintype.card {h : Tables D // decZero h = l}`.
Here are the exact row interfaces.

```lean
def fresh' (e : Rows T a D R) : Bool :=
  decZero (phiShift D book (dk.dec e.2.1.1 e.2.2.1 e.2.2.2.2).1 e.2.2.1)

def fresh_prefixed (e : Rows T a D RP) : Bool :=
  fresh' (stripPrefix T a D Q R e).1

theorem oldEligible_base_card (b : Base) (l : Bool) :
    Fintype.card {e : Rows T a D R //
      rowBase T a D R e = b ∧ oldEligible F T a D R e = l} =
      Fintype.card (Tickets T.p) * tableCount l * dk.N

theorem fresh_base_card (b : Base) (l : Bool) :
    Fintype.card {e : Rows T a D R //
      rowBase T a D R e = b ∧ fresh' e = l} =
      Fintype.card (Tickets T.p) * tableCount l * dk.N

theorem same' (b : Base) (l : Bool) :
    Fintype.card {e : Rows T a D R //
      rowBase T a D R e = b ∧ oldEligible F T a D R e = l} =
    Fintype.card {e : Rows T a D R //
      rowBase T a D R e = b ∧ fresh' e = l}

theorem same_prefixed (b : Base) (l : Bool) :
    Fintype.card {e : Rows T a D RP //
      rowBase T a D RP e = b ∧ oldEligible F T a D RP e = l} =
    Fintype.card {e : Rows T a D RP //
      rowBase T a D RP e = b ∧ fresh_prefixed e = l}

def tagRow_fresh (e : Rows T a D R) : Option T.B
def obsHead_fresh (e : Rows T a D R) : Starts × DigTab

theorem hdead (e : Rows T a D R) (dead : fresh' e = false) :
    tagRow_fresh e = none
```

tagRow_fresh on a live row returns the tag for the raw word,
decoded dummy secret, and shifted table spliced with the decoded
dummy messages, together with the row's coin and decoded fiber.
The positive kernel mass at a realized decoder slot rules out
none and a zero-weight fiber on a live row. The coin ticket supplies
positive weight. The splice invariance supplies the live-leaf
evidence. On a dead row tagRow_fresh returns none.
obsHead_fresh always returns the starts of its decoded salt and
the decoder applied to the original message words. Those are
definitions of the two observables, including for unusable rows.

The slot-facing count uses precisely the field from
ReaderConcretePopulation2752, with T and F corrected as above.
Here panels must be the concrete panel map whose scan and selected
game yield the same decoder and start laws. A general-purpose
theorem with agreement of those laws as inputs is a useful helper
and does not meet the final leaf by itself.

```lean
theorem freshRowCount (b₀ b : T.B) (r : Starts) (H : DigTab) :
    castQ (((Finset.univ.filter fun e : Rows T a D R =>
      tagRow_fresh e = some b ∧ obsHead_fresh e = (r, H)).card : ℚ) /
      (Fintype.card (Rows T a D R) : ℚ)) =
      castQ (T.w b) *
        Pr[= r | tab (fun _ : Message =>
          (config (ReaderCharge.gameAt F T Q
            (slots T a Q panels b₀) tg.hu b)).r0Dist)] *
        Pr[= H | tab (fun _ : Salt × Message =>
          ReaderCharge.optionsAt F T Q (slots T a Q panels b₀) b)]
```

The leaf theorem posterior_kernel_same_and_rows will return the
old and fresh base-count equalities, the two matching equalities,
hdead and the slot-facing freshRowCount over these definitions.
Use the existing liftedPerm2752 for downstream reindexing. The
checklist currently lists only R.13.2.1. Supplying an arbitrary
paid base, carry, panel agreement or message-invariance proof as a
new hypothesis does not close the leaf. The base and input wiring
and the concrete carry and panel links need review before that
assembly. This note makes no build or closure claim.

For the first transcription, express posteriorWt as one product over
`(Salt × Message) × Option Answer`. The factor at `(rm,o)` is
`if w = words rm then 1 else 0` when `o = dec (words rm)` and
`unifFiberWt dec o w` otherwise, with `w := fib (rm,o)`.
This is the paper's product with the observed entry separated.
Each factor sums to one, by the equality indicator in the first
case and unifFiberWt_sum_one in the second. Apply Fintype.prod_sum
to make the finite product of sums. The same argument applies to
sfWeight. Their nonnegativity follows factorwise. Use
Draw.support of the resulting rational Law to obtain sfDraw.
This portion uses only declarations already present on main.

### Finite product used by ker

Parameterize the normalization calculation by finite, inhabited
types S, A, K and X for seed tables, salt tables, dummy secret and
dummy messages. For U : S → Bool and dec : S → BitVec 256 →
Option Answer, write x as (seed, salt, dummy, messages, fib).
Define option mass to have all mass at none when U seed is false,
and at some fib with mass posteriorWt (dec seed) words fib when
U seed is true. Its sum on Option FibTab is one by sum_option.

The Lean interface for this part of the kernel is

```lean
def posteriorProductWt (U : S → Bool)
    (dec : S → BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256)
    (x : S × A × K × X × Option FibTab) : ℚ

theorem posteriorProductWt_seed_salt_mass (U : S → Bool)
    (dec : S → BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256) (seed : S) (salt : A) :
    (∑ x : K × X × Option FibTab,
      posteriorProductWt U dec words (seed, salt, x.1, x.2.1, x.2.2)) =
      ((Fintype.card S : ℚ) * (Fintype.card A : ℚ))⁻¹

theorem posteriorProductWt_sum_one (U : S → Bool)
    (dec : S → BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256) :
    (∑ x : S × A × K × X × Option FibTab,
      posteriorProductWt U dec words x) = 1
```

posteriorProductWt is option mass times the inverse of the product
of the four cast cardinalities. Split the tail product into the
three sums. Use sum_option for the innermost sum, then cancel the
two dummy cardinalities. For total mass split off the two leading
coordinates. The marginal is constant there and sums to one.
This is exactly the computation of §5.5 specialized to the kernel
functions once the concrete decoder is supplied.

### Slot counts and the shifted table count

The following are the finite cardinality steps from §§5.3–5.4.
Use the existing DecodedKernel with finite inputs B and outputs X,
and a finite projected seed type S. In the first statement pick
any projection seed : X → S.

```lean
theorem DecodedKernel.projected_count (dk : DecodedKernel ker)
    (b : B) (h : Tables D) (seed : X → S) (y : S) :
    (Fintype.card {s : Fin dk.N // seed (dk.dec b h s) = y} : ℚ) =
      (dk.N : ℚ) * ∑ x : {x : X // seed x = y}, ker b h x.val
```

Partition slots by their entire decoded output. The equivalence
sends a slot to its decoded value in the selected seed, together
with that same slot in the fiber over the value. The inverse
forgets the value. Use card_sigma, dk.count, and mul_sum.
The concrete decoded_seed_card follows from the kernel marginal.

Next assume S inhabited, and let shift : S → Equiv.Perm (Tables D)
be the quarter shift for each seed. Define the exact independent
counting step for Eq. (2) as

```lean
theorem DecodedKernel.shifted_table_count (dk : DecodedKernel ker)
    (b : B) (seed : X → S) (shift : S → Equiv.Perm (Tables D))
    (good : Tables D → Bool) (l : Bool)
    (marginal : ∀ h y,
      (Fintype.card {s : Fin dk.N // seed (dk.dec b h s) = y} : ℚ) =
        (dk.N : ℚ) / Fintype.card S) :
    Fintype.card {p : Tables D × Fin dk.N //
      good (shift (seed (dk.dec b p.1 p.2)) p.1) = l} =
      Fintype.card {h : Tables D // good h = l} * dk.N
```

Partition pairs (h,s) first by seed (dk.dec b h s), then by h.
The code's intermediate type is the dependent sum over y : S,
then h in the subtype given by good (shift y h) = l, then s in
the seed-y fiber at h. The forward map stores y and both pair
components. The inverse discards y and uses the inner fiber
equation to recover the original membership witness. Cast
cardinalities to the rationals and expand the two sigma sums.
The marginal makes the innermost cardinality constant. In each
y term, shift y restricts to an equivalence with the subtype
given by good h = l. The rational sum is now the number of seeds
times this fixed table count times dk.N / card S. Since S is
inhabited, cancel card S and use injectivity of the cast. This
proves the table-and-slot factor in fresh_base_card. The row
count additionally factors the tag ticket out of the base fiber.

### Factoring the actual row type

In the Rows notation above, keep arbitrary `R : Type` with
Fintype and fix `b : Base`. A row has five fields
(tag ticket, raw ticket, table, coin ticket, auxiliary value).
The base equation fixes the second and fourth fields. Forward and
inverse maps drop and restore those fixed fields. This proves the
following count factors without assumptions about the row laws.

```lean
theorem old_base_factor (b : Base) (l : Bool) :
    Fintype.card {e : Rows T a D R //
      rowBase T a D R e = b ∧ oldEligible F T a D R e = l} =
    Fintype.card {t : Tickets T.p // decide (usable (F (T.key t.1))) = l} *
      (Fintype.card (Tables D) * Fintype.card R)

theorem fresh_base_factor
    (test : RawTable → Tables D → R → Bool) (b : Base) (l : Bool) :
    Fintype.card {e : Rows T a D R //
      rowBase T a D R e = b ∧ test e.2.1.1 e.2.2.1 e.2.2.2.2 = l} =
    Fintype.card (Tickets T.p) *
      Fintype.card {p : Tables D × R // test b.1.1 p.1 p.2 = l}
```

For old eligibility keep the predicate on the tag ticket. For the
fresh test keep it on the pair of table and auxiliary component.
Transport its raw argument along the first projection of the base
equation. For the prefixed equality, stripPrefix preserves the
tests and base. Its restriction yields each unprefixed fiber times
the full type Tp (min 4 (Q - 2)). These are applications of the
factorizations in §§5.4 and 5.9. The old tag-ticket marginal still
has to be computed for the chosen forward leaves.

### Weighted tag tickets

For finite I and finite inhabited Y, let p be a nonnegative rational
law on I and let w (i,y) = p i / card Y. The tag-ticket identity in
Eq. (1) takes the exact form

```lean
theorem tickets_uniform_right [Nonempty Y] (p : I → ℚ)
    (nonneg : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (good : Y → Bool) (l : Bool) :
    let w : I × Y → ℚ := fun z => p z.1 / Fintype.card Y
    Fintype.card {t : Tickets w // good t.1.2 = l} * Fintype.card Y =
      Fintype.card (Tickets w) * Fintype.card {y : Y // good y = l}
```

Partition selected tickets by (i,y) with y in the selected subtype
and keep the ticket number as the innermost Fin coordinate. Cast
the cardinality to the rationals and use copies_cast. For fixed i
the sum over the selected y is constant, equal to the selected
cardinality times p i times scale w divided by card Y. Sum over i
using one. The same calculation without the restriction proves w
has total mass one. Use tickets_card for the full ticket count.
Multiply the selected count by card Y and cancel the denominator,
which is positive. The application takes I to be the raw word and
dummy secret coordinates of forwardLeaves and Y to be Tables D.
The product-law identity for that leaf type can use Root.prior
and raw_one. This is the weighted argument in §5.4 and does not
assert equal numbers of raw labels.

### Two scalar factors for freshRowCount

The word factor from §5.1(iii) is most directly used before
dividing by the number of words.

```lean
theorem fiber_card_mul_unifFiberWt (dec : BitVec 256 → Option Answer)
    (o : Option Answer) (w : BitVec 256) :
    ((Finset.univ.filter fun v => dec v = o).card : ℚ) *
      unifFiberWt dec o w = if dec w = o then 1 else 0
```

If w is in the fiber, its existence gives positive cardinality
and the reciprocal cancels that cardinality. If w is outside a
nonempty fiber its weight is zero. If the fiber is empty its
cardinality is zero even though the fallback weight is positive.

For §5.10 use Projection.start, which is the natural cast of the
salt word into ZMod (2^92). The exact count is

```lean
theorem start_fiber_card (r : Salt) :
    Fintype.card {w : BitVec 256 // start w = r} = 2^164
```

Map a preimage word to its high quotient by 2^92. It lies below
2^164. Map an index k back using writeStart of the word with
natural value k·2^92. The existing start_write proves the inverse's
membership. The equality writeNat shows that its high quotient
is k. In the other direction the low remainder of the original
word is r.val by ZMod.val_natCast, so recombining quotient and
remainder recovers the word. Taking cardinality of this equivalence
gives the stated count. The per-message factor in §5.10 is this
count divided by the full word-space cardinality.

### Cleaned table and message splice

The audited §5.3 portion uses the following exact definitions.
The result type of msgCoordinates is Finset Query.

```lean
def msgCoordinates : Finset Query :=
  (Finset.univ : Finset (Salt × Message)).image (fun rm => msg rm.1 rm.2)

def spliceMsg (h : Tables D) (dummy : ↥msgCoordinates → BitVec 256) :
    Tables D :=
  fun q => if held : q.val ∈ msgCoordinates then dummy ⟨q.val, held⟩ else h q

def cleanTab (h : Tables D) : Tables D :=
  fun q => if q.val.2.toNat % 256 = 3 then 0 else Uniform2752.Reader.PM.mask h q

theorem cleanTab_phiShift (book : ∀ r, isQuarter r → ringQuery r ∈ D)
    (S : Loc → BitVec 256) (h : Tables D) :
    cleanTab (phiShift D book S h) = cleanTab h

theorem cleanTab_spliceMsg (h : Tables D) (dummy : ↥msgCoordinates → BitVec 256) :
    cleanTab (spliceMsg h dummy) = cleanTab h
```

In the first equality apply phiShift_mask pointwise. In the second,
low byte three gives zero on both sides. At a different byte the
query is outside msgCoordinates by msg_low and the image definition.
There spliceMsg returns h. Expanding PM.mask now gives equality
whether or not the coordinate is a quarter read. These equalities
do not assert that the decisions or all live-mask fields survive
the splice. The paid-calls footprint lemma handles the decisions.

For forwardLeaves the product index is a dependent-sum presentation.
Use the equivalent form of tickets_uniform_right with
`J : Type`, `e : J ≃ I × Y`, the specified `w : J → ℚ`, and
equality `w j = p (e j).1 / Fintype.card Y` for every j.
Replace the selection by `good (e t.1).2 = l`. Keep the scale of
the original w throughout. Equiv.sum_comp transfers the full
normalizing sum. In the selected-ticket equivalence send its index
through e and carry the ticket number unchanged, using copies w at
the corresponding original index in the dependent sum. This avoids
introducing a second scale.

For the concrete product alias
`L := (forwardLeaves D hb C).2.2`, the exact specialization is

```lean
theorem forward_ticket_table_count (D : Finset Query)
    (hb : Bank.book ⊆ D) (C : Calls D) (good : Tables D → Bool)
    (l : Bool) :
    let L := (forwardLeaves D hb C).2.2
    Fintype.card {t : Tickets L.p // good (L.key t.1).2.2 = l} *
      Fintype.card (Tables D) =
      Fintype.card (Tickets L.p) *
        Fintype.card {y : Tables D // good y = l}
```

Take I = (RawTable × SecretKey) × Unit and Y = Tables D. Reassociate
the explicit Root.Leaf for unitDraw and Block.finish. Its key's last
coordinate is y. Its weight is Root.prior on the first raw/secret pair
times 1/card Y. Root.prior is rawMass divided by the secret-space size.
Summing over the secret coordinate cancels that size, and raw_one
gives total mass one. The Unit coordinate has one element. This
specialization uses the selected forward tables and never reassigns
their prior weights. The proof applies to any supplied C because
forwardLeaves itself ignores C. The concrete choice of C is needed
when identifying good with the actual eligibility test.

### Eq. (1) at the real forward tags

Use `TagInputs.T` at the actual forward tag construction with the
four constant raw/secret adapters of LogRows.failure. For arbitrary
well-typed C and its live selector, the exact old count is
oldEligible_base_card stated above with R any finite auxiliary type
and dk.N replaced by Fintype.card R. The tag-ticket part is unchanged
by refining the selector, because TagInputs.T retains toLeaves.
On each old tag ticket, the Boolean predicate is decZero of the
last component of L.key by at_key. Thus the identity on tickets
restricts to an equivalence between these two subtypes. Substitute
that count into old_base_factor and the result follows from
forward_ticket_table_count by associativity. This argument needs
no splice invariance. The concrete selection of C can be supplied
when that paper step has been resolved.

### Eq. (2) and the reserved prefix

For the actual Rows type with `R = Fin dk.N`, set
`fresh e := good (shift (seed (dk.dec e.2.1.1 e.2.2.1 e.2.2.2.2)) e.2.2.1)`.
With the decoded slot marginal from shifted_table_count, the
fresh-base count is the exact fresh_base_card above with good in
place of decZero. Instantiate fresh_base_factor with this test.
At the fixed raw ticket use shifted_table_count and reassociate
the product. Combining with Eq. (1) gives same' after instantiating
the same test on forward rows.

For the reserved prefix, an exact intermediate statement is

```lean
theorem prefixed_base_factor (f : Rows T a D R → Bool)
    (b : PosteriorBase a) (l : Bool) :
    Fintype.card {e : Rows T a D RP // rowBase T a D RP e = b ∧
      f (stripPrefix T a D Q R e).1 = l} =
    Fintype.card {e : Rows T a D R // rowBase T a D R e = b ∧ f e = l} *
      Fintype.card (Tp (min 4 (Q - 2)))
```

The restriction of stripPrefix proves this by preserving rowBase,
with the inverse given by reconstruction from the row and tape.
At oldEligible the same restriction preserves the test because
it keeps the tag ticket. Apply the factorization to the old and
fresh subtypes. same' replaces the unprefixed count and both sides
include the same prefix cardinality.

### Positive evidence for a fresh tag

A realized decoder slot gives positive mass without any additional
hypothesis on the decoded value. In DecodedKernel's context the
exact statement is

```lean
theorem DecodedKernel.mass_pos_at_slot (dk : DecodedKernel ker)
    (b : B) (h : Tables D) (s : Fin dk.N) :
    0 < ker b h (dk.dec b h s)
```

The count records a nonempty fiber, witnessed by s. Cast its
positive size, rewrite dk.count and use positivity of dk.N.
For a coin ticket, the analogous positive mass is obtained
from its finite index and copies_cast.

For a positive posterior product at a live seed, the optional
fiber is some and has positive sfWeight. The Lean consequence is

```lean
theorem posteriorProductWt_live_fiber (U : S → Bool)
    (dec : S → BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256)
    (x : S × A × K × X × Option FibTab)
    (live : U x.1 = true) (positive : 0 < posteriorProductWt U dec words x) :
    ∃ fib, x.2.2.2.2 = some fib ∧ 0 < sfWeight (dec x.1) fib
```

The none branch at a live seed has zero mass. In the some branch
positive product mass implies positive posteriorWt. At any factor
of the posterior product, zero would annihilate the whole product.
The factor is nonnegative, so each is positive. At an unobserved
entry it is already the selector weight. At the observed entry,
positivity forces the pinned equality, placing the word in the
nonempty decoder fiber at that entry. Its reciprocal weight is
positive. Multiply the selector factors to obtain the conclusion.
This checks the evidence required to construct the selector index,
independently of the splice's live test.

## Literal application of the repaired count

[ReaderPosterior54Repair2752.md](https://github.com/bramcohen/shrincsplus-ring-golf/blob/cc2ef2893/docs/reduction/ReaderPosterior54Repair2752.md)
audits the application of the two base counts. Package the
marginal conversion separately from the same-calls equality.

In the DecodedKernel context with `ker : B → Tables D →
S × A × Y → ℚ`, use

```lean
theorem DecodedKernel.seed_count_of_seed_salt_mass
    {A Y : Type} [Fintype A] [Nonempty A] [Fintype Y] [Nonempty S]
    {ker : B → Tables D → S × A × Y → ℚ} (dk : DecodedKernel ker)
    (mass : ∀ b h s a,
      (∑ y : Y, ker b h (s, a, y)) =
        ((Fintype.card S : ℚ) * (Fintype.card A : ℚ))⁻¹)
    (b : B) (h : Tables D) (s : S) :
    (Fintype.card {i : Fin dk.N // (dk.dec b h i).1 = s} : ℚ) =
      (dk.N : ℚ) / Fintype.card S
```

Use projected_count with Prod.fst. The output subtype is equivalent
to A × Y. Its forward map keeps the second projection and its
inverse pairs that value with s. The projection equality and subtype
extensionality give the inverse laws. In the sum over A × Y apply
mass to the inner sums, then multiply by card A and cancel it
using nonemptiness. This is the paper's marginal sum at the original
table h.

The count application uses the following statement with the
same calls C throughout. The explicit normalized instantiation
is C := paidBase hb input and shift := phiShiftEquiv D book in the
context above.

```lean
theorem forward_decoded_same [Nonempty S]
    (D : Finset Query) (hb : Bank.book ⊆ D) (C : Calls D)
    (sel : (forwardLeaves D hb C).2.2.LiveLeaf
      (fun k => usable (LogRows.failure hb C k)) → Draw)
    (a : Adversary SignerLog.sub.sizes)
    {kernel : RawTable → Tables D → X → ℚ} (dk : DecodedKernel kernel)
    (seed : X → S) (shift : S → Equiv.Perm (Tables D))
    (marginal : ∀ raw h y,
      (Fintype.card {s : Fin dk.N // seed (dk.dec raw h s) = y} : ℚ) =
        (dk.N : ℚ) / Fintype.card S)
    (b : PosteriorBase a) (l : Bool) :
    let T := (tagInputs2752 D (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
      (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C) hb C sel).T
    Fintype.card {e : Rows T a D (Fin dk.N) // rowBase T a D (Fin dk.N) e = b ∧
      oldEligible (LogRows.failure hb C) T a D (Fin dk.N) e = l} =
    Fintype.card {e : Rows T a D (Fin dk.N) // rowBase T a D (Fin dk.N) e = b ∧
      decide (usable (LogRows.decisions hb C
        (shift (seed (dk.dec e.2.1.1 e.2.2.1 e.2.2.2.2)) e.2.2.1))) = l}
```

Apply forward_old_base_card with the fixed selector and R = Fin dk.N.
Apply fresh_decoded_base_card with
good := fun h => decide (usable (LogRows.decisions hb C h)).
The product expressions coincide by card_fin, so their equality
composes the two count formulas. The prefixed equality is
same_prefixed_of_same applied to forward_decoded_same, keeping the
prefix multiplier independent of the matched row.

### Exact message observation mass

The independent coordinate sum from the audited §5.10 is useful
before providing the installed game and scan bridge. Its unnormalized
form is

```lean
theorem posteriorWt_observation_mass (dec : BitVec 256 → Option Answer)
    (fib : FibTab) (obs : (Salt × Message) → Option Answer) :
    (∑ words : Salt × Message → BitVec 256,
      if (fun rm => dec (words rm)) = obs then posteriorWt dec words fib else 0) =
    sfWeight dec fib *
      ∏ rm : Salt × Message,
        ((Finset.univ.filter fun w => dec w = obs rm).card : ℚ)
```

Regroup posteriorWt over the pair of indices. The observation
indicator is the product of coordinate tests, so each message
coordinate contributes its own sum over the actual word. At one
coordinate rm write o := obs rm and remove o from the product
over options. If the actual word w decodes to o, the omitted
factor is the indicator of w = fib (rm,o) and the factors over the
erased set are selector weights. If w decodes elsewhere the whole
summand is zero. Summing leaves the product over the erased set
times the indicator of dec (fib (rm,o)) = o. Replace that indicator
by fiber cardinality times unifFiberWt using
fiber_card_mul_unifFiberWt. Reinsert the factor at o. This argument
includes an empty o-fiber. Expand the independent coordinate
product by Fintype.prod_sum and regroup the entire selector product
as sfWeight. The uniform message-table divisor is separate.

### Message coordinates in the row count

Use msg_inj to identify Salt × Message with the image defining
msgCoordinates. For each domain D holding those addresses, split
the table at that image. Write

```lean
def msgIndex : (Salt × Message) ≃ ↥msgCoordinates
abbrev OffMessage (D : Finset Query) := {q : ↥D // q.val ∉ msgCoordinates}
def msgWords (present : ∀ rm : Salt × Message, msg rm.1 rm.2 ∈ D)
    (h : Tables D) : Salt × Message → BitVec 256
def tableMessageEquiv (present : ∀ rm : Salt × Message, msg rm.1 rm.2 ∈ D) :
    Tables D ≃ ((OffMessage D → BitVec 256) × (Salt × Message → BitVec 256))
theorem msgWords_phiShift (present : ∀ rm : Salt × Message, msg rm.1 rm.2 ∈ D)
    (book : ∀ r, isQuarter r → ringQuery r ∈ D)
    (S : Loc → BitVec 256) (h : Tables D) :
    msgWords present (phiShift D book S h) = msgWords present h
theorem spliceMsg_eq_iff
    (h y : Tables D) (dummy : ↥msgCoordinates → BitVec 256) :
    spliceMsg h dummy = y ↔
      (∀ q : OffMessage D, h q.val = y q.val) ∧
      (∀ q : ↥D, ∀ held : q.val ∈ msgCoordinates, dummy ⟨q.val, held⟩ = y q)
```

The image membership witness proves surjectivity of msgIndex;
msg_inj proves both projections agree for injectivity.
tableMessageEquiv restricts at off-message queries and uses
msgWords for the second projection. Reconstruct by testing
membership in msgCoordinates. For a query in the image its
message index is uniquely recovered by msgIndex.symm, and the
query reassembled by present has the same value. For a query
outside the image the first projection recovers its word
directly. Conversely, a query constructed from rm has index rm
by the other inverse law. These pointwise equations prove both
inverse laws of tableMessageEquiv. Check phiShift at each message
query with phiShift_off_quarter. All ring queries have low byte
231 and every msg query has low byte 3, so such an equality is
impossible. Finally, function extensionality reduces the splice
equivalence to the two branches of the membership test.

### Start table mass

The independent start-table factor of §5.10 is

```lean
theorem start_table_fiber_fraction (r : Starts) :
    (Fintype.card {salt : Message → BitVec 256 //
      (fun m => start (salt m)) = r} : ℚ) /
      (Fintype.card (Message → BitVec 256) : ℚ) =
      (Fintype.card Starts : ℚ)⁻¹
```

Use the equivalence between the function fiber and the dependent
product of the individual start fibers. It evaluates at each
message and carries the corresponding pointwise equality. The
inverse takes the underlying functions and applies function
extensionality to their equalities. By start_fiber_card each
factor has size 2^164. The full function table has one 2^256-word
choice per message. Dividing the powers therefore raises
2^164 / 2^256 = (2^92)⁻¹ to the message cardinality. This is
the reciprocal cardinality of Starts, since Salt has 2^92
elements. The link to the installed game's r0Dist remains a
separate game agreement.

### From rational factors to the decoder's laws

The normalized version of the message observation sum puts
one uniform word denominator at each coordinate:

```lean
theorem posteriorWt_observation_fraction (dec : BitVec 256 → Option Answer)
    (fib : FibTab) (obs : (Salt × Message) → Option Answer) :
    (∑ words : Salt × Message → BitVec 256,
      if (fun rm => dec (words rm)) = obs then posteriorWt dec words fib else 0) /
      (Fintype.card (Salt × Message → BitVec 256) : ℚ) =
    sfWeight dec fib *
      ∏ rm : Salt × Message,
        (((Finset.univ.filter fun w => dec w = obs rm).card : ℚ) /
          (Fintype.card (BitVec 256) : ℚ))
```

Divide posteriorWt_observation_mass by the cardinality of the
message table type. By Fintype.card_fun this cardinality is
the product of the same word cardinality over the coordinates.
Distribute the denominator through that product. Each factor
on the right is the existing rational decP from
Uniform2754StatusKeyed. The latter file's decP_prob and
probOutput_tab connect their product to the independent option
table law once the installed decoder is identified.

The selector's own scalar probability also needs its fallback.

```lean
theorem unifFiberWt_prob (dec : BitVec 256 → Option Answer)
    (o : Option Answer) (w : BitVec 256) :
    Pr[= w | unifFiber dec o] = ENNReal.ofReal (unifFiberWt dec o w : ℝ)
```

For a nonempty fiber and an element decoding to o, use
probOutput_unifFiber_self. Cast the reciprocal of the positive
fiber cardinality to ENNReal. On a nonempty fiber and a word
decoding elsewhere apply probOutput_unifFiber_ne. Both sides
are zero. An empty fiber gives the uniform word draw directly
by unfolding unifFiber; cast the reciprocal of the full word
cardinality. This verifies the fallback on both sides of the
scalar law. Taking products by probOutput_tab then identifies
the sfWeight law with SF, without any premise about the
installed scan or subsequent mask overlays.

### Summing a fixed spliced tag table

The exact table part of the audited §5.10 sum is

```lean
theorem spliceMsg_sum_words
    (present : ∀ rm : Salt × Message, msg rm.1 rm.2 ∈ D)
    (target : Tables D) (W : (Salt × Message → BitVec 256) → ℚ) :
    (∑ x : (↥msgCoordinates → BitVec 256) × Tables D,
      if spliceMsg x.2 x.1 = target then W (msgWords present x.2) else 0) =
      ∑ words : Salt × Message → BitVec 256, W words
```

Reindex the second component by tableMessageEquiv. In the
new coordinates (dummy, outside, words), the splice equation
is exactly the conjunction of two function equalities:
outside equals the restriction of target off msgCoordinates,
and dummy equals the restriction of target to msgCoordinates.
For the second restriction, embed a message address q in D
using present at msgIndex.symm q. Its query value is q by the
inverse law of msgIndex, so proof irrelevance makes this
restriction independent of the choice of its membership proof.
To compare the restrictions use spliceMsg_eq_iff in both
directions and function extensionality. The two sums over
dummy and outside then select single terms. The message
coordinate retains the original words, and its sum is exactly
the right hand side. The probability denominator of the
original table and dummy draws stays outside this identity.

### Decoder event mass for the fixed-table row count

At a fixed raw value b and original table h, the event in §5.10
constrains the decoded output by its spliced tag, start function
and option observations. It can be counted before exposing the
individual coordinates:

```lean
theorem DecodedKernel.event_count (dk : DecodedKernel ker)
    (b : B) (h : Tables D) (event : X → Prop) :
    (Fintype.card {s : Fin dk.N // event (dk.dec b h s)} : ℚ) =
      (dk.N : ℚ) * ∑ x : {x : X // event x.val}, ker b h x.val
```

Use projected_count with the Boolean projection
fun x => decide (event x) and requested value true. The two
slot subtypes have identical underlying slots because the
Boolean test is true exactly when event holds. The same
identity on decoded outputs reindexes the return sum. Since
dk.N is positive, this equality also lets division by dk.N
replace the normalized slot count by the rational mass of
the event. The raw and coin ticket factors then use the
already defined tickets_mean on the indicators of their
required values. This argument keeps the coin index even
when two indices have identical physical tapes.

## Kernel and row count with a specified carry reader

Use a function `readCarry : RawTable → Tables D → Carry point2752`
to write the finite construction. Its only table argument in the
construction is `cleanTab h`. In particular no factorization
hypothesis on this function is needed. The choice of this function
for the physical scan remains a separate obligation.

Define the following, with the paidBase, book, and message presence
inputs fixed as above.

```lean
bell r h := quietScan (readCarry r (cleanTab h))
decAt r h := decoderP point2752 (bell r h) (LogRows.decisions hb C h)
kernel r h := posteriorProductWt
  (fun seed => decide (usable (LogRows.decisions hb C (phiShift D book seed h))))
  (fun seed => decAt r (phiShift D book seed h))
  (msgWords present h)
decoded := mkDecodedKernel kernel kernel_nonneg kernel_sum_one
```

The two proof fields of decoded are pointwise applications of
posteriorProductWt_nonneg and posteriorProductWt_sum_one. For each raw
key, table, seed, and salt table,
`posteriorProductWt_seed_salt_mass` gives the reciprocal of seed
cardinality times salt-table cardinality. Apply
`DecodedKernel.seed_count_of_seed_salt_mass` with the last three
coordinates grouped as one product. The first coordinate of a
decoded slot then has uniform count `N / card Seed`. This leaves all
four auxiliary coordinates independent before conditioning on the
option fiber.

For a live forward leaf with key `k`, the selector is the product of
the positive support of `(coinSample a).law` and
`sfDraw (decoderP point2752 (bell k.1 k.2.2) (LogRows.failure hb C k))`.
The failure projection uses the same C as the forward law. The
first selector coordinate samples exactly the positive coin tickets,
and the second samples positive fiber tables of the key's decoder.
Use this selector in tagInputs2752 with the four row adapters above.

The row equality is `forward_decoded_same D hb C sel a decoded
Prod.fst (phiShiftEquiv D book) decoded_seed_count`. The left set
uses `oldEligible (LogRows.failure hb C)` and the right uses
`decide (usable (LogRows.decisions hb C shifted))`. Both share the
base consisting of raw key, installed public key, and coin. This
proves equality for every base and both Boolean values. It does not
require identifying the carry with a physical panel. The panel
built with carry `readCarry k.1 (cleanTab k.2.2)` has input
`bell k.1 k.2.2` by the definition of `ReaderLeaf.physical`.
An equality about an already-fixed independent panel requires a
justification that its carry is this same value.
