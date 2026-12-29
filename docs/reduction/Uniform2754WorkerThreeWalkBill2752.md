# Refined Walk bills by width at 2,752

The 69 width ceilings for loads 6 through 28 sum to
**113.464697411 µG**. With the three existing paid bounds for
loads 3 through 5 the terminal allowance is **114.847216979 µG**.
The [converter and replay](scripts/Uniform2754WorkerThreeWalkBill2752.py)
use one forward sum per width and a common terminal calculation
per load. The [exact check](scripts/Uniform2754WorkerThreeWalkExact2752.py)
also computes all eight stages separately at loads 6 through 9.

**Correction.** The stage tables in [Walk](Uniform2754WorkerThreeWalk.md),
[Spill](Uniform2754WorkerThreeSpill.md), [HighWalk](Uniform2754WorkerThreeHighWalk.md)
and [LastWalk](Uniform2754WorkerThreeLastWalk.md) used the admission
polynomial from [PairUnit](../../src/Alias29ContactsPairUnit.lean).
The natural Walk uses [RefinedGate](../../src/Uniform2754ChainRadiusProofPalette.lean)
at both the ordinary steps and the terminal step. This changes tag
three and the spare factors. The former totals 103.713903664 and
105.096406426 µG do not certify the corresponding Walk claims.
This note supersedes their price tables for loads 6 through 28.
The three small paid bounds used here have their own suppliers.

The result is a conditional paper bound. The source identifications
and prefix proofs in §6 remain inputs. The arithmetic replays give
no kernel timing or proof of a Lean declaration.

## 1. Replacement inputs for the joint sum

Use `piece`, `widthCost`, `splitWidths` and `glue` as specified in
[WalkPort](WalkPort2752.md#1-common-terms). Put t.val = q−1, i in
Fin 3, u = Event.width i and S equal to the threshold function for q. For each of the three
width columns below the required statement is

    widthCost S t i ≤ U(q,u) / 10^9.

The proof bounds the whole width directly. It supplies the three
inequality arguments of `glue` without constructing a per-stage
`Receipt`. One ceiling on a sum need not pay separately rounded
stages. For instance the three width ceilings at q = 6 sum to
232209. Rounding each of the 24 exact stages would cost 232218.

| q | U(q,16) | U(q,32) | U(q,64) | Sum |
|---:|---:|---:|---:|---:|
| 6 | 218599 | 13499 | 111 | 232209 |
| 7 | 1563959 | 104190 | 844 | 1668993 |
| 8 | 7884025 | 568936 | 4594 | 8457555 |
| 9 | 30398747 | 2383077 | 19227 | 32801051 |
| 10 | 92889271 | 7928510 | 64035 | 100881816 |
| 11 | 239459408 | 22290820 | 180465 | 261930693 |
| 12 | 543879801 | 55280370 | 448998 | 599609169 |
| 13 | 1061337104 | 117959808 | 962342 | 1180259254 |
| 14 | 1889075194 | 229860740 | 1885353 | 2120821287 |
| 15 | 2899342553 | 386556946 | 3189657 | 3289089156 |
| 16 | 3989851635 | 583198626 | 4843070 | 4577893331 |
| 17 | 5038144716 | 807888049 | 6755094 | 5852787859 |
| 18 | 6171731097 | 1086587434 | 9153766 | 7267472297 |
| 19 | 7069388508 | 1366688873 | 11600439 | 8447677820 |
| 20 | 7847055810 | 1667043648 | 14265358 | 9528364816 |
| 21 | 8469326757 | 1976629146 | 17047935 | 10463003838 |
| 22 | 8460068453 | 2172961879 | 18917936 | 10651948268 |
| 23 | 7582536496 | 2142228643 | 18819337 | 9743584476 |
| 24 | 7209447308 | 2240366148 | 19862293 | 9469675749 |
| 25 | 6697585329 | 2291799264 | 20540470 | 9009925063 |
| 26 | 5035435297 | 1899095757 | 17262788 | 6951793842 |
| 27 | 5605192463 | 2325885050 | 21442005 | 7952519518 |
| 28 | 4071153418 | 1863627514 | 17518419 | 5952299351 |

For [RetainJointPort](RetainJointPort2752.md) substitute the following
list and use its cap and sum together in `terminalOfRows`. These are
proposed terms in the same `Joint2752` namespace.

```lean
def refinedTicks : List ℕ :=
  [0, 0, 350957700, 54626071, 976935797, 232209, 1668993,
   8457555, 32801051, 100881816, 261930693, 599609169, 1180259254, 2120821287,
   3289089156, 4577893331, 5852787859, 7267472297, 8447677820, 9528364816, 10463003838,
   10651948268, 9743584476, 9469675749, 9009925063, 6951793842, 7952519518, 5952299351]

def refinedCap (t : Fin 28) : ℚ := (refinedTicks.getD t.val 0 : ℚ) / 10^9

def RefinedRows : Prop := ∀ t : Fin 28, 6 ≤ t.val + 1 → joined t ≤ refinedCap t

theorem refinedSum : (∑ t, refinedCap t) = 114847216979 / 10^9 := by
  decide +kernel
```

With the [direct price](Uniform2754WorkerThreeRetainSat2752.md) of
1016.442277 µG the combined price before the single 0.123 µG fee
is 1131.289493979 µG. With the [grouped price](Uniform2754WorkerThreeGroupedPair2752.md)
of 1016.573717 µG it is 1131.420933979 µG. The respective margins under
1136 are 4.710506021 and 4.579066021 µG. Each comparison requires
its own direct price proof. The first two loads vanish. The three
small suppliers cost 1.382519568 µG in total. The use of
[measured](../../src/Uniform2754ChainRadiusProofJointShiftLightJoined.lean)
at large loads is explained in §6.

## 2. The admission coefficients

A window w = (k,x,y,z,tx,ty,tz) has k followers and x,y,z positions
of ages one, two and three. The counts sum to at most q. A zero
age has tag zero. Write n = q−k−x. Let (D,N) be
[scale](scripts/Uniform2754WorkerThreeSixInputs.py) at (u,b) and
put v = D/2048. Use variables E and H for early and late entrants.
Compute the coefficient g(e,l) of E^e H^l in the following product.

* For each age-two badge a use 1+v a (H + [a=4] E).
* For each age-three badge a use 1+v (a E + H).
* For the n−y−z spares use (1+N(E+H))^(n−y−z).

For a positive age, use the row below through its count. Fill the
remaining positions with ones.

| Tag | First badge | Second if present | Later badges |
|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 |
| 1 | 2 | 1 | 1 |
| 2 | 4 | 2 | 1 |
| 3 | 4 | 1 | 1 |

Indeed [eraseThree](../../src/Uniform2754ChainRadiusProofTag.lean)
first sends 3 to 2. Then `trim` uses the original tag and sends
the resulting badge 2 to 1 at that age. The first badge remains 4.
The spare factor in `RefinedGate.integerBlock` uses N for both
entrants at every y,z. For instance y = 1, ty = 3, z = 0, n = 1
gives g(1,0) = 4v. The old rule gave zero.

Both [incomingWord](../../src/Uniform2754ChainRadiusProofJointShiftAge.lean)
and [rowWeight](../../src/Uniform2754ChainRadiusProofJointShiftRow.lean)
read this polynomial. The source base is one plus the value of
the product at (1,1). The total degree is at most n, so the unique
digit is e+(q+1)l. The exact replay uses 16q bits instead. Indeed
N ≤ v ≤ 4032 and (1+8v)^q < 2^(16q). The C++ replay keeps the
coefficients separately.

At a start the [prescribed](../../src/Uniform2754ChainRadiusProofJointShiftMass.lean)
mass Pⱼ(w) is the state weight plus the old amount for the lit
count k, **at each marked state**. Its tags are bits. With k,x,y,tx,ty
fixed, the common y factor is (1+vH)^(y−ty) (1+2vH)^ty. Multiply
this by the sum over z,tz of

    Pⱼ(w) (1+v(E+H))^(z−tz) (1+v(2E+H))^tz
          (1+N(E+H))^(n−y−z).

This is the Horner sum in [young](scripts/Uniform2754WorkerThreeSixFlow.py).
It uses the same refined rule because the starting tags are bits.
It sums masses before the rank action. In particular it cannot be
used to erase ordinary tags.

## 3. Replace the eight suffix evaluations by one forward sum

Fix q,u. Let L_b = deckUnit gridUnit i q b. The
[deck recurrence](scripts/Uniform2754WorkerThreeSixInputs.py) is

    L₇ = 4096^q · 8 · 23120^(q+1) · G,     G = 10^6 · 2^320,
    L_b = D^q · 8 · (16 R_b)^(q+1) L_{b+1}     (1 ≤ b ≤ 6),

with R₁ = 255 and R_b = 1445 afterwards. Thus α_b = L₁/L_b is a
positive integer. The [ticket](../../src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean)
at p = 7−b has denominator 2^192 L_b for b = 1 through 7.

At p = 7 use the [root argument](WarmStages2752.md#three-families).
There are no arrivals at zero. Empty demand with outgoing bit zero
fails the first word test. With bit one the next demand would have
to include bit zero. Block one starts at 4−a ≥ 1 for the width
indices a = 1,2,3. Hence the numerator vanishes term by term.

### One step

Use b = 1,…,6. The ordinary input is (i₀,w) and uses bits (i₀,true).
The start uses (false,false). For each (e,l) with e+l ≤ n set

    c = k+e+l,    rem = min(y,n−e−l),    tr = if rem = 0 then 0 else ty.

Take the [rank terms](scripts/Uniform2754WorkerThreeWalk.py) at
`kind(u,b), k, e, l` with these bits. An output (h,s,t,r) has bit h,
follower count s, tag t and integer multiplicity r. Send to

    (h, s, c−s, x, rem, t, tx, tr)

the input mass times

    g(e,l) D^(q−e−l) (16 R_b)^(q−c) r.

At a pooled start use the mass-weighted g from §2 just once.
The tag t is reset to zero at s = c. In
[SixRank.group](scripts/Uniform2754WorkerThreeSixRank.py) empty
demand gives tags 0,1. Drop its h = 0 term at a start, before
the reset. For e+l > 5 use the wide projection with the same
demand restrictions. Else evaluate the signed mask differences
before rounding or grouping nonnegative entries. See
[the rank reduction](WarmStages2752.md#reducing-the-shared-walk).

The rank loop only sees (k,x,tx,rem,tr,e,l,mode) after admission.
The three modes are start, ordinary bit zero and ordinary bit one.
Sum at that key first. The destination is valid since c+x+rem ≤ q.
Tags of x and rem are copied with the zero reset. All ordinary
steps set the second bit of the continuation to true.

### Forward identity

Let S_b and A_b be the start and ordinary maps **on continuation
values** given by this step. Their transposes act on masses.
Use M₁ = 0 and compute

    M_{b+1} = A_bᵀ M_b + α_b S_bᵀ P_{b−1}.

For any continuation F on the next state the invariant is

    ⟨M_{b+1},F⟩ = ∑_{r=1}^b α_r ⟨P_{r−1}, S_r A_{r+1} … A_b F⟩.

For b = 1 the product after S₁ is empty. For the induction step
distribute the dot product, apply the preceding identity to A_b F
and add the new start. The only exchange is of finite sums.
For componentwise upper approximations the same induction gives
an upper bound against every nonnegative continuation. This also
permits checking consecutive steps in separate declarations.

Let End(h,w) be the sum over d : Fin 4 of `fast 5 gridUnit i q d h false w`.
Let End₂(w) use `false true` on the direct start. Use §4 to evaluate
them. The common numerator and width price are

    Z = ⟨M₇, End⟩ + α₇ ⟨P₆, End₂⟩,
    widthCost S t i = weight(u,q) Z / (2^192 L₁).

This follows by the invariant at six, the direct ticket at p = 0
and the zero root. The [weight](scripts/Uniform2754WorkerThreeSixInputs.py)
is 10^6 times `Load.commonPrice i t` times `Load.unitCap i`. The
sum over d distributes across the linear steps. Keep all menu
ceilings inside their original summands.

At the Lean boundary decode the source digits **before** multiplying
by α_b or merging masses. The 1363-bit `billVector` slots and the
590-bit incoming bounds concern one original argument. They give
no such bound for a scaled sum. A scalar step uses the coefficient
at its own index, then works entirely in naturals.

## 4. Factor the terminal price before the hot and cold sums

Use `fast` and [contracted](../../src/Uniform2754ChainRadiusProofJointShiftLightContract.lean).
At b = 7 the factor for (e,l) is

    g(e,l) 4096^(q−e−l) 23120^(q−c),     c = k+e+l.

It is common to all widths. The next calculation gives the
multiplier of this factor, summed over d. The same terminal
function can therefore serve all three widths.

### Selected rows

Let off be 0 or 1 for the incoming bit, or 2 for the direct start.
For each nonzero four-bit word m and set bit d let

    prefix = m mod 2^d,    due = 2 prefix + [off = 1],
    r = popcount(due),     m′ = m−prefix.

For off = 2 discard due = 0. Keep 2r ≤ e+l < 26+2r. For
0 ≤ s ≤ c−r use the individual
[mask_rows](scripts/Uniform2754WorkerThreeSixEntry.py) coefficient
at (k,e,l,due,m,s). Sum coefficients with the same (r,d,m′,s)
as in [selected](scripts/Uniform2754WorkerThreeWalkFees.py).

For a fixed such key use the hot rows at (x,tx) and the cold rows
at (q−c−x,y,z,ty,tz). When d ≥ 2 set z and tz to zero in the
cold row. Keep the two separate maxima for quiet and full minus
quiet in [splitLanes](../../src/Uniform2754ChainRadiusProofJointShiftLightSplitMenu.lean).
For a hot term (t,h,quiet) and cold term (u₀,l₀) put

    p = t+u₀,   D = h+l₀,   on = s+p,   a = c−s,
    t′ = if quiet then t else max(0,t−1),
    z₀ = x−t−h,   L = q−c−p−D.

Here p is local to the menu. Use p ≤ 25 and D at least 2 for
q = 6,7, at least 1 for q = 8,…,19, at least 0 thereafter. These
minimum degrees are checked on all front rows. Skip c above q
minus the minimum. We have 0 ≤ z₀ ≤ L.

### Fee at a fixed selection

Let Bᵥ(D,i,y₀) be the integer from
[sparse](scripts/Uniform2754WorkerThreeMenu.py) at rear mask v,
assignment degree D, fresh count i and price index y₀. It uses
shift 84q before the extra factors 2048^(−i−D). Explicitly, for
front (n,0,f) and rear (e₀,i,j₀) with ticket integers A and B,
add at overlap b

    A B choose(f,b) (e₀−i)↓b 2^(42(2q−n−e₀)),
    D = n+e₀−i−b,    y₀ = f−b+j₀.

Here ↓ is the falling factorial. Use b ≤ min(f,e₀−i), D ≤ q−c,
i ≤ c, and high for **both** entries exactly when n > 12 or e₀ > 12.
Then y₀ ≤ D+i. Use [front and rear](scripts/Uniform2754WorkerThreeMenuRows.py)
with the original pads, draw ceilings and repetition ceilings.
The front takes the coefficient maximum over μ from r through
min(2r,c) at d,m′. The rear uses radius two at r = 0 and four
otherwise. The isolated masks 4 and 8 use limit on through five,
then min(q,10) through ten and min(q,11) afterwards. Other rear
masks use their ordinary rows.

Let P(v,j) be the [last rank](scripts/Uniform2754WorkerThreeMenuRank.py)
integer at (s,p,t′), with the original ceiling at shift 500.
Write Tⱼ(i) for the [positive price numerator](Uniform2754WorkerThreeMoments.md)
with denominator M = (1020 · 32400²)^79. For j ≥ 6 use M at zero
and zero elsewhere. Define

    C = 2048 + X,    H = 2048 + 8X.

On a price column X is the forward shift. For example
(H T)(i) = 2048 T(i) + 8 T(i+1). On a polynomial X is the ordinary
indeterminate. Form the two arrays

    Rᵥ(i) = ∑_{j≤on} P(v,j) 2048^j (H^(on−j) Tⱼ)(i),
    Fᵥ(X) = ∑_{i≤a} a↓i H^(a−i) ∑_{y₀} Bᵥ(D,i,y₀) X^y₀.

R uses indices 0 through q−on. F has degree at most D+a.
Compute once for 0 ≤ z ≤ L

    Q(z) = ∑_v ∑_y [X^y]Fᵥ · Rᵥ(z+y).

All lookups exist since L+D+a = q−on. For each possible z₀ the
integer tariff is

    ceil( G D! ∑_{z=0}^L [X^z](C^(L−z₀) H^z₀) Q(z)
        / (2^(500+95q) M) ).

Multiply this integer by the hot and cold coefficients and sum.
Then multiply by the selected rank coefficient, sum over keys
and apply the outer factor for (e,l). Each tariff is rounded
before multiplication by the hot, cold or selected coefficients.

### Why the factorization is exact

In the [original dot](scripts/Uniform2754WorkerThreeMenu.py) the
recent count is c+x+u₀−h = c+p+z₀. For a surviving fresh count
i ≤ a and j ≤ on the early count and length satisfy

    early = recent−j−i = (a−i)+(on−j)+z₀ ≥ 0,
    length = q−j−D−i,     length−early = L−z₀ ≥ 0.

Thus the two truncated subtractions give exactly these counts.
The dot uses C for length−early shifts and H for early shifts.
Partition the powers of H as displayed. The three resulting
factors give F, R and the final z₀ polynomial by finite
distributivity. In the denominator of `divisor` cancel the
2048^(3q) in `dot_product`, leaving 84q+11q bits in addition
to the last rank and M. The remaining 2048^j belongs in R.
For j ≥ 6 the shifted column times 2048^j has only its constant
entry M · 2048^on. Hence it is safe to combine these ranks
**after** their separate ceilings.

For a normalized implementation use C = 1+X/2048 and H = 1+X/256,
replace T, P, B by their values divided by M, 2^500 and 2^(84q)
respectively, omit 2048^j in R, multiply the i summand of F by
2048^(−i) and take the final ceiling with multiplier G D!/2048^D.
Indeed j+(on−j)+(a−i)+L = q−D−i. This is the form in
[the C++ sweep](scripts/Uniform2754WorkerThreeWalkBill2752.cpp).

## 5. Natural checks of the upper numerators

For each q the three pairs (m,e) in
[UPPER](scripts/Uniform2754WorkerThreeWalkBill2752.py) represent
upper numerators m · 2^e in the common denominator of §3. They
are outputs to reproduce. The two obligations for each width,
with its weight written W/V and V > 0, are

    Z ≤ m · 2^e,
    10^9 W m · 2^e ≤ U(q,u) V · 2^192 L₁.

All 69 final exponents are nonnegative. The second comparison
and minimality of each U for this upper numerator are small
integer tests. The default command in §7 checks just this part.

For the first comparison use the exact finite sums in §§2–4 or
a sequence of checked upper bounds. The replay uses the following
integer operations from [Bound](scripts/Uniform2754WorkerThreeHighWalk.cpp).
A nonzero number is (m,e), with 2^63 ≤ m < 2^64 and e signed.
Write up(x,d) = ceil(x/2^d) for d ≥ 0.

* On input A/B require A · 2^max(0,−e) ≤ B m · 2^max(0,e).
  Represent zero separately.
* For addition choose the larger exponent e. Move the other
  mantissa to e by up with the exponent gap. Add. For multiplication
  take the exact mantissa product and add the exponents.
* To shorten a positive word x by d bits use up(x,d) and add d
  to the exponent. If the result is 2^64, renormalize it to 2^63
  with one more exponent bit. A power-of-two scale just changes e.
* At a tariff ceiling use up(m,−e) if e < 0 and retain the original
  number otherwise.

Every operation dominates its exact nonnegative counterpart
since x ≤ 2^d up(x,d). The mantissa product fits in 128 bits.
The unchanged hot and cold integer expansions have total mass
at most 17^28 < 2^128 for each choice of flags. Take differences
and maxima on the original integer rows. An upward value for
each of two operands would be insufficient to justify subtracting
them. The signed rank inversion is also done before normalization.

### A finite proof schedule

For each q, first check the final book and each front and rear
region. At fixed (c,r,d,m′,s) form F once per (v,limit,D). Form
R once per (s,p,t′,v) across all front panels. Fold these into
Q and use each Q for all z₀. Discard Q after accumulating the
hot rows for this panel. Store the two resulting arrays indexed
by (k,e,l,off,x,tx) according to whether d ≤ 1. The cold dot then
needs no menu lookups. Cache End by window and off across widths.

For a width store only the current and next mass arrays. At fixed
n,k,x,tx the intermediate rank input of §3 needs at most

    3 · (1+4n) · choose(n+2,2)

cells for (mode,rem,tr,e,l). Use the actual support e+l+rem ≤ n
when reading. The mass arrays need

    2 ∑_{k+x+y+z≤q} tags(x) tags(y) tags(z)

cells each, where tags(0) = 1 and tags(a) = 4 for a > 0. For a
proof by tables, fix an order of the finite keys and compare one
partial sum at a time. For a block of terms prove that a bound
on the input accumulator and checks on the additions imply a
bound on the output accumulator. The exact nonnegative sums
can be reindexed. Reordering *rounded* sums
can change the final pair, so rerun the last integer comparison
when using a different order.

### Exact products for a natural-number evaluator

The inner price loop is a correlation. For one v set m = D+a,
A(X) = ∑_{y=0}^m [X^y]Fᵥ X^(m−y) and B(X) = ∑_i Rᵥ(i) X^i.
Read coefficients m through m+L of A B. Their sum over v is Q.
A fixed v needs one natural multiplication at a radix strictly
greater than A(1) B(1). If either factor vanishes, use zero.
Otherwise this same radix also fits each input digit.

Two more products give **all** L+1 final dots. Define

    Bin(w)(n) = ∑_{j=0}^n choose(n,j) w(j),    0 ≤ n ≤ L,
    u(i) = 2048^i Q(L−i),    J(j) = Bin(u)(L−j).

The dot at z₀ is Bin(j ↦ 7^j J(j))(z₀). Indeed H = C+7X,
so C^(L−z₀) H^z₀ is a sum of choose(z₀,j) 7^j X^j C^(L−j).
The dot with X^j C^(L−j) is exactly J(j). For a single Bin call,
put f = L! and b(j) = f/j!. In

    (∑_j b(j) w(j) X^j) (∑_j b(j) X^j)

coefficient n is f b(n) Bin(w)(n). Use the same coefficient-sum
test for the radix and divide each digit exactly. All coefficients
are nonnegative integers. The sampled tariff check in §7 compares
both product identities before any ceiling. They apply to the
exact arrays, independent of the C++ rounding order.

A similar product works in the rank loop. At fixed k,x,tx,rem,tr,
mode and r = e+l let p_l be the entering panel value. At fixed h,t
write T(l,s) for the corresponding rank terms, adding repeated
destinations after the tag reset. With c = k+r use

    (∑_l p_l X^(r−l)) (∑_{l,s} T(l,s) X^(l+(2r+1)s)).

Digit r+(2r+1)s is the desired dot. The possible differences of
the two l indices lie in [−r,r], so only equal indices contribute.
Choose the radix by the coefficient sums as before. Multiply by
the common scale of §3 after extraction. A finite checker can
split this product by s without changing any exact digit.

For scale, counting the operations in the separate-array sweep
at q = 6 gives 8,358 slots per mass array, 55,215 nonzero panel
entries over all widths and steps, and 387,475 rank terms at
those entries. At q = 28 the corresponding counts are 3,400,714,
82,800,297 and 5,644,223,401. The price correlation alone uses
4,405,257,655 scalar products there. Thus the high loads still
need batching or a further reduction in a kernel implementation.
The forward identity eliminates repeated suffix expansion. It
does not by itself establish a feasible kernel cost.

## 6. Connecting the calculation to Lean

The following are proposed proof steps. Several of the source
lemmas are marked untested. No Lean compilation is assumed.

1. Use [billWeight_eq](../../src/Uniform2754LightTicketRecords.lean)
   and [pooledWeight_cross](../../src/Uniform2752LightWidthWeight.lean)
   to match W/V to the chosen width. Identify each threshold pair
   and each prefix state with
   [streams](scripts/Uniform2754WorkerThreeSixPrefix.py). Use
   `settingsAt t` through q = 19. For q ≥ 20 use the explicit pair
   (ceil(10000 u^q / weight), ceil(10000 · 2^192 / weight)).
   Keep the projection and spill ceilings separate. Establish the
   prefix weights through step six and the strict storage tests at
   steps zero through five. Only those six states require encoding.
2. For p = 1,…,6 use
   [encodeStored](../../src/Uniform2754ChainRadiusProofJointShiftLightStore.lean)
   and [finalStage_ungrouped_p](../../src/Uniform2754LightStageSplit.lean).
   The latter identifies the start with a finite sum over individual
   prescriptions. Alternatively use
   [incomingEq](../../src/Uniform2754ChainRadiusProofJointShiftLightStage.lean)
   to retain the grouped start. Its slot width 198+14n is at most
   590. Specialize the rank equality at a single window before
   distributing over the prescribed mass.
3. Unfold [walk](../../src/Uniform2754ChainRadiusProofJointShiftLightWalk.lean)
   once. Use [vectorCostEq and vectorRead](../../src/Uniform2754ChainRadiusProofJointShiftLightVector.lean)
   to identify the scalar transition, including the rank table,
   demand restrictions, outgoing bit and zero-tag reset. For
   ordinary inputs the bound on g in §2 suffices for the incoming
   digit hypothesis. Use [canon and nextLe](../../src/Uniform2754LightWalkFees.lean)
   for the relevant state domain. The transpose identity of §3 is
   proved on this domain by `Finset.sum_comm` and distributivity.
4. Identify the selected ranks, flag maxima, menu program,
   isolated limits and ticket rows with `WideFinal.contracted`.
   Prove the chosen price at each original index is the stated
   positive difference divided by M or supply a pointwise upper
   comparison before the tariff ceiling. Check the last rank
   catalogue and its individual ceilings. Use §4 to factor the
   resulting finite dot products. The minimum-degree tests are
   part of this step.
5. Apply §5 and clear the positive denominator of the width sum.
   For q ≤ 19 use [joined_eq_sum](../../src/Uniform2754LightJoinedSplit.lean).
   For q ≥ 20 use [joined_large](../../src/Uniform2754LightLargeTickets.lean),
   [flightUpper](../../src/Uniform2754ChainRadiusProofJointShiftLightTop.lean)
   with `validated`, `Check grid S t` and `ready grid S t`, then
   [entire](../../src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean).
   In both cases use `splitWidths` and the three inequalities in
   `glue`. The high-load setup checks remain separate inputs.

## 7. Reproduction

Run from the repository root with Python 3.11 or later. A C++20
compiler supporting unsigned 128-bit integers is needed for either
replay option of the first program. Set `CXX` to choose it.

```sh
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeWalkBill2752.py
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeWalkBill2752.py --load 6
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeWalkBill2752.py --all
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeWalkExact2752.py
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeWalkExact2752.py --tariffs
```

The first command converts the 69 stored pairs to ceilings. The
next two regenerate the inputs for one or all loads and compare
each output pair. They use [HighWalk.output](scripts/Uniform2754WorkerThreeHighWalk.py)
only for the books, tickets, transition terms, prefix masses and
scales. The new program constructs the refined admissions itself.
The six columns are q, three separate ceilings, their sum and the
ceiling after adding the three unrounded upper prices. The last
column totals 113464697387. The 24 billionths it saves would need
a joint comparison across widths. This note uses the separate caps.

For the 23 ASCII rows with single spaces and final line feeds the
SHA-256 is

    26205fd74659aa4628e6cdf0f57ab5f51c3f9fe7927094eccf62c2ff272d3878

The C++ calculations alone used about 2053 CPU seconds over the
23 loads in one run. The largest observed process peak was
1,925,890,048 bytes at q = 28. These figures exclude input
generation. They are measurements of the replay.

The exact program compares a backward recursion on individual
prescriptions with the factored forward computation. It constructs
badges by erasure and trim in the backward calculation, and uses
the original menu dot products. To compare stages, run the exact
forward sum a second time with each start multiplied by B^p, for a
power of two B larger than the untagged Z. Every stage numerator
is at most Z, so the eight digits recover the eight exact prices
after scaling. This checks 96 rational values, including the zero
roots. The two calculations share the prefix, rank and menu data.
Use `--load 6` to restrict the exact check to q = 6. The optional
`--tariffs` run compares individual menu prices at q = 13,20,28
across the degree and count boundaries. It checks the correlation
and both binomial transforms against the literal coefficients.

The load-six run also revisits the separate [Six](Uniform2754WorkerThreeSix.md)
counter certificate. With the refined polynomial the same 8,358
seed and 57,456 transfer inequalities pass, and the 34-bit upward
rounding still reproduces all 252 counter entries, including the
zeros. Thus the change preserves that coarser calculation under
its own menu hypotheses. The sharper q = 6 width claims in §1
use the full Walk.
