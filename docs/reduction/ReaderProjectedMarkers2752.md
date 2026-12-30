# Deletion, first launches and the owner-map estimate

## Proposed Lean statements

For [R9](ReaderR9Proof2752.md) §§1,4,5 on main `7f5578b85`, using the
interfaces of ReaderResidual2752 at `23348c9ae`. These are separate targets
for transcription. Use Classical, Finset and noncomputable definitions.
The coordinate b includes the full retained destination data but no
replica number. Multiplicity is attached to b **after** deletion.

~~~lean
abbrev cell {Z B V : Type} (π : Z → B) (val : Z → V) (b : B) (v : V) :=
  {z : Z // π z = b ∧ val z = v}

theorem splitDeleted {Z B V : Type} [Fintype Z] (π : Z → B) (val : Z → V)
    (m : B → ℕ) (bal : ∀ b v, Fintype.card (cell π val b v) = m b) :
    ∃ e : ((Σ b, Fin (m b)) × V) ≃ Z,
      ∀ b v, π (e (b,v)) = b.1 ∧ val (e (b,v)) = v

def marked {Z B : Type} (π : Z → B) (I : Z → Prop) (z : Z) :=
  ∃ w, I w ∧ π w = π z

theorem through {S Z B : Type} (π : Z → B) (w z : Z) (eq : π w = π z)
    (run : Z → ℕ → S) (n : ℕ)
    (init : run w 0 = run z 0)
    (step : ∀ i < n, ∀ z', π w = π z' → run w i = run z' i →
      run w (i+1) = run z' (i+1)) :
    ∀ i ≤ n, run w i = run z i

theorem untilHit (agree hit : ℕ → Prop) (stop : ℕ)
    (init : agree 0)
    (step : ∀ i < stop, agree i → hit i ∨ agree (i+1)) :
    (∀ i ≤ stop, agree i) ∨ ∃ i < stop, hit i ∧ ∀ j ≤ i, agree j
~~~

S is the real configuration including control and public
history, with the oracle external. For the charge use the following
dependent type so the two injections are directly usable in kc_usable_le.

~~~lean
abbrev Pad := 3115008

structure Slots {P : Type} (N : ℕ) (mark inSign : P → Prop)
    (star mid : ℕ → Prop) where
  signs : Finset (Fin N)
  signOf : {p // mark p ∧ inSign p} → ↥signs
  launch : {p // mark p ∧ inSign p} → Fin 26
  distinguish : Function.Injective (fun q => (signOf q, launch q))
  padSlot : ↥signs × Fin Pad → {i : Fin N // star i.val}
  padInj : Function.Injective padSlot
  midSlot : {p // mark p ∧ ¬ inSign p} → {i : Fin N // mid i.val}
  midInj : Function.Injective midSlot

theorem slots {P : Type} [Fintype P] (N : ℕ)
    (mark inSign : P → Prop) (star mid sign : ℕ → Prop)
    (atSign : P → ℕ) (launch : P → Fin 26) (place : ℕ → Option P)
    (realUnique : ∀ p q, mark p → mark q → atSign p = atSign q →
      launch p = launch q → p = q)
    (apart : ∀ i, sign i → ¬ star i)
    (paid : ∀ p, mark p → inSign p →
      Pad ≤ atSign p ∧ atSign p < N ∧ sign (atSign p) ∧
      ∀ j < Pad, star (atSign p - Pad + j))
    (lost : ∀ p, mark p → ¬ inSign p →
      ∃ i < N, mid i ∧ place i = some p) :
    Nonempty (Slots N mark inSign star mid)
~~~

For the quantitative part all probabilities below are finite averages.
The next two targets suffice for a uniform word table. They avoid a
measure-theoretic concentration library. In the first, successive maps
use distinct rows. In the second, I may be a union of two lines.

~~~lean
def avg {A : Type} [Fintype A] (g : A → ℝ) :=
  (∑ a, g a) / (Fintype.card A : ℝ)

def prob {A : Type} [Fintype A] (E : A → Prop) :=
  avg (fun a => if E a then (1 : ℝ) else 0)

def fee : ℝ := 1 / 2^128

def followMap {W Y : Type} (lab : W → Y) (k : ℕ)
    (a : Fin k → Y → W) (x : Y) :=
  (List.finRange k).foldl (fun y i => lab (a i y)) x

theorem preimageTail {W Y : Type} [Fintype W] [Nonempty W]
    [Fintype Y] (lab : W → Y)
    (near : ∀ y, (Fintype.card Y : ℝ) * prob (fun w => lab w = y)
      ≤ 1 + 1 / 2^56) (k : ℕ) (hk : k ≤ 15) (y : Y) :
    prob (fun a : Fin k → Y → W =>
      2^20 < (univ.filter (fun x => followMap lab k a x = y)).card)
      ≤ 1 / 2^4095

def offDiag {I Y : Type} [Fintype I] (u w : I → ℝ) (g : I → Y) :=
  ∑ i, ∑ j, if i ≠ j ∧ g i = g j then u i * w j else 0

theorem collisionTail {I W Y : Type} [Fintype I] [Fintype W]
    [Nonempty W] [Fintype Y] (lab : W → Y)
    (size : Fintype.card I ≤ 2 * Fintype.card Y)
    (near : ∀ y, (Fintype.card Y : ℝ) * prob (fun w => lab w = y)
      ≤ 1 + 1 / 2^56)
    (small : ∀ y, prob (fun w => lab w = y) ≤ 63 / 64 * fee)
    (u w : I → ℝ) (hu : ∑ i, u i = 1) (hw : ∑ i, w i = 1)
    (bu : ∀ i, u i ∈ Set.Icc 0 (2^20 * fee))
    (bw : ∀ i, w i ∈ Set.Icc 0 (2^20 * fee)) :
    prob (fun a : I → W => fee < offDiag u w (lab ∘ a)) ≤
      (Fintype.card Y : ℝ) / 2^2042 + 1 / 2^4095
~~~

The union interfaces keep the base and fibre estimates separate.

~~~lean
theorem badFraction {Z T : Type} [Fintype Z] [Fintype T]
    (tests : T → Z → Prop) (num : Fintype.card T ≤ 2^320)
    (each : ∀ t, prob (tests t) ≤
      ((2:ℝ) * (131 * 2^121) + 1) / 2^4095 + (131 * 2^121) / 2^2042) :
    prob (fun z => ∃ t, tests t z) ≤ 1 / 2^1500

theorem repeatFraction {V T : Type} [Fintype V] [Fintype T]
    (rep : V → Prop) (first : T → V → Prop)
    (num : Fintype.card T ≤ 119808)
    (cover : ∀ v, rep v → ∃ t, first t v)
    (each : ∀ t, prob (first t) ≤ fee) :
    prob rep ≤ 119808 * fee
~~~

In both cases bound the indicator by the sum of the test indicators,
commute finite sums and multiply the uniform bound by num. For empty
sample types the average is zero.

## Coordinate balance and real replay

Fix p. Let V be the words at the genuine row-one degree-seven packets
for its 4n quarter sites and five nonces each. Ring.unique separates
all 20n addresses. Compute the operands from the deep table, which
survives deletion. Thus a retained b determines the same addresses
for every completion. Use the image of the retained projection as B.
Keep ρ, the two key coordinates, player coins and the entire remaining
destination restriction.

Use the full PM destination count at fixed ρ, key and coins. This uses FF
on fine usable classes (exchange summed over suffix tapes) and identity
on the unusable part. In the raw table preimages of installation, replace
the V words by v' on a table having v. This is invertible by replacing
them with v. Installation neither writes those addresses nor computes
any installed word from them. The retained deep data give the same
addresses in both directions. Consequently the multiplicity m b is
constant across v, positive on the image. For splitDeleted use the
inverse of Fintype.equivFinOfCardEq (bal b v) on the replica number,
then forget the subtype. The inverse sends z to its two projections
and the index of z in that very cell. After substituting the projection
equalities the inverse laws reduce to the cell equivalence laws.
Apply separately for each p to get splitP. Never compare replica numbers
between places.

Take a witness w of marked for the I_p of R9 §2.2, including Clear,
not merely ILaunch. Fix its earliest inactive issuing sign step i and
the owner call for the winning visit. Use the dynamic call at 0x718c,
0x7244 or 0x72fc, with position in memory at 4320, before entry.
The witness has All on the actual calls. Any previous launch at p
would see the same upper carry by R1, the same deep fill, the same
initialized menu and owner packet replies. Deterministic replay through
the successful owner return gives success there too. Within the sign
this would end the scan earlier. In a previous sign it would give an
earlier inactive issue. Thus this is the first launch at p. Its zero-based
ordinal in the sign is below 26 by paid failures and room (below 15 for
the cap), and the sign ordinal is below 2^40 by underCap.

Key generation, message frames, upper requests, deep rows 45 through 2
and other owners miss V by tag, row or position. This includes paid
misses and the immediately preceding fill. At the first public ask for
V there is no cached answer and no preceding ticket at p. Closure from
other places cannot release either row-two zero there. The first disjunct
of QData.Hit holds because the first operand is genuine and unavailable.
It does **not** test pnonce. This contradicts Clear even for an unexamined
nonce. Thus no internal or external pre-marker read uses V.

For through, induct on i up to the marker step. At equal configurations
a deterministic nonquery step is identical. At a request the witness
address lies in the common retained domain by the preceding paragraph
and runDomain containment. The answers and next states agree. Include
the control stack and sign and launch counters, and stop at entry,
without making any assertion about the new owner return. This proves
the step premise of through without inspecting z's future. At a given z
the resulting pair of ordinals determines a single actual position.
Keys.pos is injective, so the marker assignment injects into
Fin (2^40) × Fin 26 even off usability. This is kc_unusable_le.

## From one real prefix to the charged service on z

Now assume only that z is usable. The sign index i in the padded tree
is determined by the common command prefix. Do not equate hidden service
states between copies. At u compare z's Run with **z's own real**
(including z's release bits). Compare only the public trace with w.
The padded trees agree since coins and public key agree. Let hit u mean
an uncached Mid with decoded owner p on z. The untilHit lemma follows by
induction, extending the all-agree branch by one step or keeping the
first hit and its prefix. Here is its step for stop i.

* Recover the common upper records from the two destination tables.
  Installed PRF, chain replies, selected upper histories and the deep
  table agree. Replay the isolated histories on the destination using
  the fixed point and the fact that free completion changes no examined
  prescription. At other places invert the same quarter rebase and
  replay the owner record. Inactive records retain their decision data
  too. Hence all failure bits agree except possibly the leaf at p.
* At an earlier sign use the common physical return from real replay.
  Its issuing place q differs from p and remains active. Every preceding
  scan candidate in that invocation is still rejected. A bare failure
  is unchanged. At a place other than p the mask agrees. A bare success
  at p could not have passed all upper stages since it did not launch
  there. The failed upper stage is common. Thus the same first present
  selector is used. Apply the writer lemma to this individual completed
  sign and its common records at q. The return and grants advance
  agreement. This uses no success assumption for later commands on z.
* A cached answer agrees by the common history. At a fresh ask the
  genuine seed test agrees by key and address. Deep and quarter hit
  tests use the retained deep labels and the same earlier ticket grants.
  Upper availability uses the same earlier openings. Recorded and
  background cells introduce no missing input. The only remaining
  possible difference is a middle test. At any other place the decoded
  record, hidden sides and release status agree. At p, if there is a
  new hit use the hit branch. Otherwise use coupled_gridP on z at this
  step. Its answer equals z's destination word even if the same address
  changed from free to prescribed or conversely. This is the agreed
  physical word since the address lies outside V. This argument uses
  no equality of the two suffix tapes.
* In the last Pad steps the nodes ask starQuery (integer 255). This is
  a background query, never Mid. The continuations ignore its answer.
  Thus a first hit necessarily precedes the padding block.

Take inSign to mean agreement at every step through i. On its complement
untilHit supplies lost, using the unique decoded packet position as
place. On inSign, Fits on w and public replay give paid on z.
Extend atSign and launch by zero off the marked set. Equal atSign implies
the same sign ordinal in z's padded real path, giving realUnique by
the ordinal injection above.

For slots take signs to be the image of atSign on marked inSign places
as elements of Fin N. Restrict launch to any sign fibre. It is injective
by realUnique, giving fib26. Send (i,j) to i−Pad+j. Its range consists
of Star steps. If i<k are distinct signs and their blocks overlap,
k−Pad ≤ i < k, so i is a Star, impossible by disjoint Raw constructors.
Within one block cancel its starting index. For midSlot choose the least
lost witness. Equality of its time identifies the same decoded place by
Option.some.inj. This constructs both injections. Apply kc_usable_le,
then hKb_of_markers with the unusable branch. The coefficient is exact
since 26 · 119808 = 3115008.

## Finite map bounds

Put N₀=131·2^121, f=2^−128, B=2^20. The independent word projection
has maximal atom m=⌈2^64/131⌉/2^185 by splitting the low 121 bits and
the independent residue limb. Thus N₀m ≤ 1+130/2^64 < 1+2^−56 and
m ≤ (63/64)f. All conditioning in the next two lemmas is just averaging
over a product with one coordinate or row held out.

**Preimages.** Starting at the singleton target, peel the k maps in
reverse order. For a current set S the next preimage size X is a sum
of |Y| independent indicators of parameter p(S). Its exponential
average at a is at most exp((1+2^−56)(exp a−1)|S|). This follows by
expanding the product and using 1+x ≤ exp x on each factor. Take
a₀=1/256 and aᵢ₊₁=(65/64)aᵢ. Through index 15 all are below 1/128
by 65^15 < 2·64^15. Then exp a−1 ≤ a/(1−a), so the coefficient of
|S| is at most the next a. Iterating the finite sums bounds the
exponential average of the final size at a₀ by exp(aₖ). On overflow
divide by exp(4096), giving less than 2^−4095. This includes k=0.

**Collisions.** For each bucket y let L and R be its u and w masses.
The uncapped statistic is ∑ LR minus the constant ∑ uᵢwᵢ. Its mean is
at most (63/64)f by independence at distinct inputs. Cap both factors
at C=2^31 f. This only decreases the statistic. It is unchanged when
every bucket has at most 2048 entries. At each bucket the exponential
average of its occupancy at 1 is at most
exp(2(1+2^−56)(exp 1−1)) < exp 6 by size and near. Thus the probability
of an overflow anywhere is at most |Y|·2^−2042.

Here is a direct concentration proof for the capped statistic H. One
changed coordinate affects at most two buckets, each by at most
C(uᵢ+wᵢ), by telescoping the two capped factors. Put
bᵢ=2C(uᵢ+wᵢ). Then bᵢ ≤ 2^53 f² and
∑ bᵢ² ≤ 4C² (2Bf) ∑(uᵢ+wᵢ) = 2^86 f³.
Enumerate I. At each prefix take the average of H over its remaining
coordinates. The increment Δᵢ in this average has mean zero over the
next coordinate and |Δᵢ| ≤ bᵢ by pairing identical suffixes. Convexity
on [−bᵢ,bᵢ] bounds the mean of exp(λΔᵢ) by cosh(λbᵢ), at most
exp((λbᵢ)²/2) by comparing power series, since (2j)! ≥ 2^j j!.
When bᵢ=0 the increment vanishes. Sum backwards over the independent
coordinates and telescope. The mean of exp(λ(H−avg H)) is at most
exp(λ²∑ bᵢ²/2). With λ=2^150 the exponent is at most 2, whereas
λ f/64 = 65536. The tail beyond f is therefore below 2^−4095.
Adding the bucket term proves collisionTail for both one and two lines.

## Specializing the maps and counting copies

Define GoodMap on the retained map table only. For each comparison below
require the stated preceding maps to have preimage sizes ≤ B, and the
current offDiag of the resulting distributions to be ≤ f. Use the
full unconditioned destination marginal. The owner unary and half-pair
maps are uniform independent word tables by PM and the disjoint address
formats. Neither these maps nor the deep table includes any deleted
row-one degree-seven pair. This is why GoodMap descends to every π.

1. Quarter, degree e<7. Push the label law through the 6−e higher
   unary maps at the site for both distributions. Use the degree-e
   unary table as current map.
2. Half. Decode two different half indices into ordered quarter nonce
   pairs and choose the first differing side. Fix both opposite labels
   y,y' in all possible ways. At degree 7 take the seven unary maps
   on the differing quarter. Embed their output laws along the two
   ordered lines with fixed opposite coordinates y,y'. Use their union
   as I, counting coincident lines once. The current map is the half
   pair table. At e<7 include each corresponding line map and the
   6−e higher half unary maps in its preceding composition. Now use the
   ordinary unary domain and current degree-e map.

Each individual composition uses at most 14 independent maps. The two
compositions may share maps. Condition on both only after applying the
preimage bound to each separately. For fixed opposite labels the current
map is independent of both. On successful preimage bounds each pushed
atom is ≤ Bm, so collisionTail applies. There are fewer than
2^37 · 384 · 300 · 8 · N₀² < 2^320 tests (use the same upper bound
for quarters without opposite labels). Hence the bad fraction is at most

    2^320 ((2N₀+1)·2^−4095 + N₀·2^−2042) < 2^−1500.

Now fix a good retained base and vary only V. Use the full possible
index lists, so adaptive stopping only removes comparisons. For a quarter
pair of nonces, equality at degree 7 costs at most m by independent
words. At the first equality in descending degree below 7 the two
inputs are distinct. Drop all earlier exclusions except this inequality.
The resulting probability is exactly the off-diagonal sum, at most f.
For a half comparison first remove the union already paid at quarters.
If the input ordered pair agrees, the differing nonce side already has
a quarter equality. Otherwise at the first equal half output the inputs
are distinct. Fix the two opposite values on their positive-mass support.
They depend only on words at another quarter site. The two differing
nonce words have independent laws after this fixing and **before**
imposing any earlier exclusions. Use the same off-diagonal bound and
average. This argument never divides by the probability of no earlier
collision.

The square-layer enumeration through ranks 615,273,210 gives the following
numbers of possible indices per owner. For rank a²+t use (a,t) for
t < a and (t−a,a) otherwise. Taking projections
and repeating for quarter indices gives the table.

| Owners | Half counts | Quarter counts | Eight times owners times sum of binomial counts |
| --- | --- | --- | --- |
| 16 | 25,25 | 5,5,5,5 | 81920 |
| 32 | 17,17 | 5,4,5,4 | 77824 |
| 64 | 15,15 | 4,4,4,4 | 119808 |

On I_p the actual owner search succeeded. The upper path therefore
succeeded and the place can be inactive only through a repeat in its
completed menu, by the owner activity criterion and rebase. Thus take
Ip in hI_of_vp_fibers to be the full-list repeat predicate, BaseGood
to be GoodMap **and** existence of an I_p witness over the retained
projection, and Bad to be failure of GoodMap alone. Use splitDeleted,
the preceding bad fraction and the per-base union bound 119808 f.
Marker constancy follows by transitivity of projection equality.
Multiplying the finite averages by their cardinalities and casting back
to rationals gives hBad and hRep exactly. The same markers enter the
two injections, without restricting the destination count to usable
or winning copies.
