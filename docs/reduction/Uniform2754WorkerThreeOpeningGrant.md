# From processed openings to the 2,752 helper event

Unrefereed paper proof at
`91188e48cc1f0f0585a26cd6e181af4019b09f77`. See
[Bytes](Uniform2754WorkerThreeBytes.md),
[Ring and owner trace](Uniform2754WorkerThreeRingTrace.md) and
[Lower inputs](Uniform2754WorkerThreeLowerInputs.md) for the
machine statements. The argument here is deterministic. Its
main conclusions are the following.

* At every processed prefix, the signed digest list has an exact
  description by message. This includes a present opening with
  a failed payload.
* At a fixed place, the final scan event is **equivalent** to
  membership of the required lower marks in a finite closure,
  with the single row-zero waiver. This covers all 46 rows and
  the active guard mark. The closure admits joins across helpers.
* The projection to the two owner rows supplies a local grant
  when the opening is available at the deadline in §5. We give
  both the fixed-table and the online rule. For this part the
  timing and the information supplied to the service matter.

We distinguish authorization, the ability to compute a response
and equality with an actual run. A coordinate in the closure is
authorized for use in this proof. No assertion that the player
knows its value follows. Conversely, proving that an operand on
a path belongs to the closure needs a separate descent argument.

## 1. Which ticket is being read

Let Π be [`point2752`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2752FinalPPoint2752.lean#L17-L25),
so `h=197`, `K=5713` and `T=75723`. Use
[`Draw2754P.read`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754DrawPLaw.lean#L13-L28)
and [`Scan2754P.event`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754FinalPEvent.lean#L20-L46).
Write `read g=(p,t)` for this specialization. Require the
[limb test](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754DrawPDigest.lean#L21-L47) on the answers
being decoded. In a draw passing `check` this follows by cases on
the test, since its false branch gives `false`. For the submitted
digest one may instead use Bytes §2. Whenever an overlay returns
`some g` and we use it below as a physical ticket, its passing
this test is an input. An arbitrary table of options has no such
property. We do not assign a physical opening to the default
case of `read`.

### 1.1 Place, route and tier

Use integer division throughout. For the four little-endian 64-bit
limbs `u,v,w,z` of g let

```
V = v / 2^14                 W = w / 4              Z = z / 2
P = 255^6                    D = 39 · 135 · 255^3
l = u + 2^64 (v mod 2^14) + 2^78 (w mod 4) + 2^80 (z mod 2)
c = (V / D) · 33546 + Z / P
q = c / 75723                token = c mod 75723.
```

In [the P layout](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754DrawPLayout.lean#L8-L61),
[`takeLow`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29Decode.lean#L6-L7) extracts the remainder
first. Hence the route and the four fields of p are given by

```
route = (l / 2^29 mod 64, l / 2^35)
p     = (l mod 512, lf1, l / 512 mod 512, lf3)
X     = (l / 2^18 mod 128) + 128 · (V mod 39)
Y     = (l / 2^25 mod 16)  +  16 · (V / 39 mod 135)
I     = X + 4992 · (Y + 2160 · (q mod 29)).
```

Indeed `fields` splits c by T and puts the quotient in `Joined`.
[`flatten` and `expand`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754DrawPMap.lean#L10-L32)
give index I and label component `q/29`, followed by
[`point I`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29Map.lean#L46-L63) giving `lf1,lf3` and
the other label component. Then `order` puts the coordinates in
the order displayed. Thus this is exactly the place of
[the 2,752 layout](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2752DigestLayout.lean#L76-L121)
and Bytes §2.1. In particular the packed position used by the
machine is the injection of p with shifts 0, 9, 19, 28. The
component bounds 512, 992, 512, 412 fit 9, 10, 9, 9 bits.

Let `a=[lf1≥960]`, `b=[lf3≥312]`. The machine profile is
`a+2b`. The argument of the event is `k=a+b`. In fact
[`multiplicity`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29Map.lean#L10-L12) gives
745, 820, 820, 828 in profile order. Apply
[`rawMass`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29Masks.lean#L38),
[`label`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29Census.lean#L7-L8) and
[`tier`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29Census.lean#L33). Therefore
[`Event.width` and `owner`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29ExternalEvent.lean#L11-L19)
give `n=16·2^k=2^d`, `d=4+k` and `o=l/2^29 mod n`, since n
divides 64. Turn j is bit j of `r=l/2^35`, for all 46 turns.

### 1.2 Rank, ordinary digits and guard

Let `t₀,t₁,t₂` be the low, middle and high base-255 digits of
`(V mod D)/5265`. Put `S=(W mod P)+P·(Z mod P)`. By the
[rank equivalence and permutation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754DrawPLayout.lean#L24-L50)
the second component of the [ticket](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754DrawPExactDraw.lean#L10-L21)
is the following single integer.

```
rank = t₀ + 255 · (t₁ + 255 · (S + P² · t₂)) < 255^15.      (1)
```

The low two divisions in
[`positions`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29Decode.lean#L22-L36) give `t₀,t₁`.
The next six radices 1445 and three radices 2025 have product
`255^12=P²`, since `1445=5·17²` and `2025=3⁴·5²`.
Consequently the next nine remainders are exactly the ones
from S, and the final quotient is `t₂`. The order in
[`splitRanks`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29PathRanks.lean#L9-L32) puts
the first eleven indices in their original order and separates
that quotient. Apply [the four lookup cases](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29Paths.lean#L12-L14)
and [`ordinaryAt`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29PathWord.lean#L21-L30) at
block `j/4` and offset `j mod 4`. This gives
`Event.digits t j = Dⱼ` for `j<44` with D as in Bytes §2.2.

For the other three digits apply
[`correctWord`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29GuardTable.lean#L11-L23)
to `t₂`. It identifies the two low nibbles and the **whole**
quotient by 256 with the three fields of
[the physical word](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29ContactsPhysical.lean#L24-L26).
Thus [`Event.last`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29ExternalEvent.lean#L20-L31)
is `(D₄₄,D₄₅,D₄₆)` with the indicated proofs of the bounds.
The terminal record uses [turns 44 and 45](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29ContactsGuard.lean#L170).
This argument uses projection from the rank. It requires no
injectivity of the alphabet when read in reverse.

## 2. Exactly the helpers of a processed prefix

Fix digest parameters δ, start function r₀ and option table B.
Here `δ.T` counts walk attempts. It is independent of the token
radix 75723 in §1. The proof works at any attempt count, in
particular at `2^25` on a 92-bit salt domain. Write
`O(m)=opening δ r₀ B m` and use
[the synchronized operations](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29ColumnSync.lean#L14-L43).
Start from [`emptyCore`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/ShrincsGolfCandidate/Bgs4/Ext2899/DetachedGameR97.lean#L103-L105).
For each processed sign m append `(m,v)` to a chronological list
J, where v is the result of the core sign lookup. This is a
mathematical record. A processed sign is one for which both
budgets allow [the sign step](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29ColumnTabs.lean#L149-L169).
There is no entry on stopping. There is one entry at the lookup
even if a subsequent response is absent. Reads and the individual
failed probes of a walk create no entries.

For the resulting core b the following hold at every prefix.

1. `TInv δ r₀ B b` and every entry of J is `(m,O(m))`.
2. `IsSignedAt b m x` holds iff there is an entry
   `(m,some (x,g))` in J for some g.
3. Filter J to present openings. Keep the **first** surviving
   entry of each message, project to g and reverse. This is
   `b.sd` as a list, including repetitions of g coming from
   different messages.
4. Each processed digest read `(x,m)` with `B(x,m)=some g`
   has `(x,m,g)∈advSeen b` or `IsSignedAt b m x`.

**Proof.** Initially use
[`tinv_empty`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29ColumnEagerInv.lean#L222-L240)
and [`empty_unsigned`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29ColumnAftermath.lean#L27-L29).
At each read or sign use
[`etouch_props`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29ColumnEagerInv.lean#L325-L328)
for the touched premise and
[`Grow`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29ColumnEagerInv.lean#L311-L323)
for persistence. A processed digest read uses
[`ehqLookup_props`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29ColumnEagerInv.lean#L441-L445)
and `askHash_ok`, proving 4 for this occurrence and adding no
signed point. This applies also to an occurrence where the
response to the machine comes from its cache, provided the core
step is made. For example
[`tickAsk`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverTrace.lean#L73-L84)
applies `askHash` in its framed branch in either case. The
[touch and read definitions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29ColumnTabs.lean#L107-L137)
including [`earlyUpd`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/ShrincsGolfCandidate/Bgs4/Ext2899/DetachedGameR97.lean#L173-L175)
leave `sd` unchanged.

For a processed sign use `askSign_ok`, which gives the exact
option, renews the invariant and restricts a new signed point
to m and its chosen salt. If the choice is `some x`, then
[`ewalk_some_acc`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29ColumnEagerInv.lean#L293-L309)
makes `B(x,m)` present. Thus a new signed point implies a present
entry in J at this step. Conversely
[`esignLookup_props`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29ColumnEagerInv.lean#L528-L534)
gives both the signed point and membership in `sd` for the
new present entry. This proves 1 and 2, and all old assertions
of 4 persist.

For the list order inspect
[`esignLookup`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29ColumnTabs.lean#L138-L147).
After touch, a previously signed message stays signed at the
same point, and the two signed branches keep `sd`. For a first
present entry, the signed branches are impossible by 2 and
persistence in both directions through touch. A hidden point
takes the present branch of
[`freshUpd`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/ShrincsGolfCandidate/Bgs4/Ext2899/DetachedGameR97.lean#L203-L205),
which prepends g. An early hit also prepends g. All absent
branches leave the list alone. This is exactly the update in
3. Other operations leave the core alone. This proves the
four statements by induction, including any terminal reads.

For comparison,
[`TInv.sd`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29ColumnEagerInv.lean#L222-L232)
gives membership of a signed digest, and
[`CoreInv.hsd`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/ShrincsGolfCandidate/Bgs4/Ext2899/BlindGameR97Inv.lean#L28-L34)
accounts for members by base pops or early records in
its own invariant. Neither premise determines order or
multiplicity across messages. The list induction above
uses the actual prepend and unchanged-list branches. For
example, if two distinct messages open to the same g,
the second first-present branch still adds a new copy.
A repeated present sign on either message adds none.
The exact ordered list here is a paper consequence.

Two consequences will be useful.

* For any m occurring in J,
  [`signedAt_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverReadout.lean#L20-L59)
  gives `signedAt b m = O(m)`, by 1 and 2. Its premise for an
  absent opening is vacuous. The point and answer of a present
  opening are independent of which occurrence is used. This
  says nothing yet about the returned bytes.
* Define `Hₚ(J)` to be the set of t for which J has a present
  entry with `read g=(p,t)`. By 3 it is exactly
  `gathered Π b.sd p` by [the definition and set lemma](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754FinalPEvent.lean#L20-L39).
  Use the order-forgetting projection **here**, after the list
  assertion. In particular `Hₚ` is monotone, even across a
  sign whose payload fails. Replacing J by a list of successful
  buffers would need a separate proof.

## 3. A finite closure at a single place

Fix p and its n and k. Let H be any set of helpers at p.
Use t for a ticket and h for a helper ticket. Write
`bⱼ(t)` for its turn, `u₋₁(t)=o(t)` and

```
s(i,β) = (2i+β) mod 2049
uⱼ(t)  = s(uⱼ₋₁(t),bⱼ(t))
vⱼ(t)  = s(uⱼ₋₁(t),1−bⱼ(t)).
```

By [`step`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29Population.lean#L8-L10) and induction
in [`Event.path`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29ExternalEvent.lean#L13-L27),
`site j = uⱼ₋₁` and `Sibling j = vⱼ` for the rows in question.
In particular the XOR of the mate bit in the integer index
occurs **before** reduction modulo 2049.

At row `0≤j≤45` allow sites `0≤i<min(2049,n·2^(j+1))` and
degrees `0≤e≤Aⱼ`, where the caps at rows 0–3, 4–7, 8–31,
32–43, 44 and 45 are respectively 7, 6, 8, 7, 11 and 35.
At fixed p all children are in range, by doubling until
saturation and by reduction afterwards. Each triple `(j,i,e)`
names a location. Its genuine value, when used, is from
Lower inputs §§2–5 at a fixed selected tree for each owner.
In particular each quarter uses its chosen nonce. Equal
values at two locations do not identify their coordinates.

For a ticket t, the following verifies the range at every
primitive send and at each requested mark.

* For `j<44` let `b=j/4`, with integer division. By §1.2 and
  [`Paths.ordinary` and `bounded`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29PathWord.lean#L8-L30),
  `Dⱼ(t)≤Paths.cap b`. At b equal to 0, 1, 2 through 7
  and 8 through 10 respectively these caps are 7, 6, 8
  and 7, exactly the four intervals just given.
* For `j=44,45` and the active terminal cut use
  [`Event.last`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29ExternalEvent.lean#L20-L22).
  Its [`GuardWord`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29ContactsGuard.lean#L127-L135)
  has natural entries a, b and c with `a≤11`, `b≤13`
  and `a+b+c=22`. Thus `D₄₄=a≤11`, `D₄₅=b≤13≤35`
  and `13+D₄₆=13+c≤35`.

In particular a join at `Aⱼ` can descend to any requested
degree in that row. This is used in the reverse implication
of (2) below.

Define C(H) as the least set of these triples with the
following rules.

1. For each h include `(j,vⱼ(h),Dⱼ(h))` for all 46 rows
   and `(45,u₄₅(h),13+D₄₆(h))`. These are the primitive sends.
2. With `(j,i,e+1)` include `(j,i,e)`.
3. For `j<45`, with both `(j+1,s(i,0),0)` and
   `(j+1,s(i,1),0)` include `(j,i,Aⱼ)`.

Rule 3 is the genuine ordered join. At a quarter it allows
the selected degree-seven result on both endpoints. No
additional test for public knowledge of its nonce is imposed.
This choice is an upper authorization. The rule only goes
from the children to their parent. It has no row-45 instance.
No seed value is a primitive send in addition to the stated
marks. The row-45 cut itself can be 35.

For a concrete construction use `−1` for an empty column.
At row 45 take the maximum primitive degree at each site,
default `−1`. Going upward, set the maximum to `Aⱼ` if both
child columns are nonempty, and otherwise take the maximum
primitive degree there, default `−1`. Include every allowed
degree at most this maximum. This set is closed by construction.
Conversely each nonnegative maximum is forced by a send or
a join of two already forced zeros, by induction in descending
row order. All lower degrees are then forced. This proves
leastness, emptiness at `H=∅` and monotonicity in H.
In particular shared descendants are looked up at the same
site after the reduction.

## 4. Exact correspondence with the event

Use [`Event.tapes` and `covered`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29ExternalEvent.lean#L23-L31)
with index type H and helper function the inclusion. For
`t` at p the following are equivalent.

* [`Event.onSet k H t`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29ExternalEvent.lean#L74-L78).
* All of the following membership tests pass.

```
(j,vⱼ(t),Dⱼ(t))               ∈ C(H)        0 ≤ j ≤ 45
(45,u₄₅(t),13+D₄₆(t))        ∈ C(H)
```

In the first line use `Event.digits t j` only for `j<44`.
At 44 and 45 use the a and b entries of `Event.last t`,
respectively. The second line uses its c entry.
Omit the first line at `j=0` **only** when `D₀(t)=0`.
All zero-degree tests at other rows are retained.

### 4.1 Ordinary tests

For a fixed j write `Sⱼ(i,e)` for the existence of h in H
with `vⱼ(h)=i` and `Dⱼ(h)≥e`. Let `Jⱼ(i)` denote
[`Joined (45−j) (j+1) i`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29ContactsRepair.lean#L39-L54)
on these tapes. For all allowed sites i and `j≤44`,

```
(j,i,e) ∈ C(H)   ↔   Sⱼ(i,e) or Jⱼ(i).                        (2)
```

The base at row 45 is only needed at e=0. A primitive
**leaf** mark has degree `13+c_h≥13` and its presence
at i is exactly `J₄₅(i)`, namely `Visited 46`. A primitive
**sibling** mark has degree `b_h`, possibly zero. Its
presence at i is exactly `S₄₅(i,0)`. These are all the
sends at that row and both suffice for zero. For the
induction step a nonempty child column is equivalent to its
degree zero being present. At each child the induction hypothesis
at zero gives either `Sent (j+1)` or `Joined (44−j) (j+2)`.
Taking this disjunction separately for each Boolean child
is precisely the recursion for `Jⱼ(i)`. Now the maximum rule
of §3 proves (2) at every e. No common witness for the two
children is needed.

At `i=vⱼ(t), e=Dⱼ(t)` the first disjunct of (2) is `GoodSend`,
and the two together give `Valid`, in either order. For
`0≤j<44` this proves the ordinary part of the equivalence
including the explicit exception in `covered`. The base at
row 45 must **not** be extended to arbitrary e with a mere
visit as witness. A visited leaf can have a smaller guard cut
than the one requested.

### 4.2 All three terminal tests

Unfold [`End` and `Guard`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29ContactsGuard.lean#L127-L155).
The fields `mid,opp,leaf,sib` are respectively `u₄₄,v₄₄,u₄₅,v₄₅`.
For a ticket w write `(a_w,b_w,c_w)` for its last word. It has
`a_w≤11`, `b_w≤13` and `a_w+b_w+c_w=22`.

* At `sib(t)` the required degree is `b_t≤13`. A helper leaf
  there suffices at every such degree. A helper sibling there
  suffices exactly when `b_t≤b_h`. By the row-45 maximum rule
  this test is equivalent to the existential `GuardS`.
* At `leaf(t)` the required degree is `13+c_t`. A helper leaf
  there suffices iff `c_t≤c_h`. A helper sibling there suffices
  iff `13+c_t≤b_h`, equivalently `b_h=13` and `c_t=0`. This
  is exactly the existential `GuardT`, including equality at 13.
* At `opp(t)` the degree is `a_t`. A sufficient helper mate
  there is precisely the second alternative of `GuardR`. The
  join alternative in (2) holds iff each of the two children
  of `opp(t)` occurs as some helper leaf or helper sibling.
  Since these make up the two children of the helper's mid,
  this is `∀ β, ∃ h, GuardX h t β` by
  [`Pair`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Alias29ContactsGuard.lean#L6-L11).
  The remaining alternative of `GuardR`, a helper mid equal
  to `opp(t)`, already implies this join with a single helper.
  Thus adjoining this alternative preserves the equivalence.

The three tests conjoin exactly as in `Guard`. This completes
the proof in both directions. Taking `H=Hₚ(J)` and
`read g=(p,t)`, §2 now identifies the condition with
`Scan2754P.event Π b.sd g`. Membership achieved at any earlier
deadline persists by §3. No assumption of disjoint owner paths
or distinct digest values was used.

## 5. Release on the two owner rows

Fix a local service for the packed p. Use owner indices
`0≤o<n`. Read the booleans α and β as bits. Project C(H)
to a Boolean set G(H) of
[`QueueSite.Coord` with owner](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportQueueSite.lean#L42-L52)
by the following biconditionals.

```
(o,.inl (α,β,e)) ∈ G    ↔   (1,4o+2α+β,e) ∈ C            0 ≤ e ≤ 7
(o,.inr (α,f))   ∈ G    ↔   (0,2o+α,f+1)   ∈ C            0 ≤ f ≤ 6.
```

Each such location occurs once. This follows by divmod by
4 and 2, using `4n≤256<2049`. Degree-zero halves are outside
the projection, as in [`root`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportQueueSite.lean#L66-L72).
We assume the identification of the local keys with these
owners and of the menu's retained values with the selected
physical values. Lower inputs §6 gives a sufficient condition
for identification with the full auxiliary reader. Passing
from there to a changed service table needs its own agreement
on the selected entries used here.

### 5.1 Forward closure and grants

G is empty initially, monotone, and
[`Forward`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverReady.lean#L12-L20).
For a quarter of degree below 7 use the next degree, hence
unary closure. At degree 7 the premise is false. For a half
with `f+1<7` use the next degree as well. At `f=6` the
premise is the two quarter zeros of this half. These are
precisely its two children, so the join rule supplies degree 7.
This argument works within each service, including when those
two zeros have different supporting issues.

By [the definition of `closure`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverClosure.lean#L18-L43)
any forward superset of a seed contains its closure. The closure
contains the seed by `enlarges`. In particular closure fixes G.

Write `H=Hₚ(J)`. On a processed sign m, after getting the current
option v but before supplying any payload, put

```
H' = H ∪ { t | ∃ x g, v=some (x,g) and read g=(p,t) }.
```

Grant all of `G(H')`, use that view to compute the response,
and keep the update regardless of the response option. On
a read leave the grant set unchanged. Starting with the empty
set the accumulated release is exactly `G(H)` at every prefix.
Indeed at a sign the earlier set lies in the proposed grant,
so their union is the new set. Its closure is again the new
set. This proves the invariant for both the bare union in
[`signBranch`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverTrace.lean#L41-L57)
and the closure in
[`publicSet` and `install`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverClosure.lean#L45-L70)
when supplied these grants. For the latter use induction over
the reverse history, applying the rule to the earlier tail and
then the most recent event. The payload is ignored when
computing the set. For services at other places the same
option can be used, with their own p in the displayed test.
Thus an issue adds tickets only at its read place. In
particular reapplying a local grant on an off-route row
does not release new marks there.

For an installed service, distinguish two pre-step
identities. On the honest walk
[`accessible`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverClosure.lean#L64-L99)
identifies its accumulated state with `publicSet` on the
honest reverse history. On the installed machine's own
run [`released`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverRetained.lean#L40-L63)
does the same on that machine's history, with arbitrary
fixed coordinate values. In each proof an ask or a done
step leaves the set alone. At a sign the offer is the
closure of the old set union the current grant. Merging
the old set a second time is harmless by `enlarges`.
[`public_forward`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverClosure.lean#L48-L61)
applies to either result. The two histories must agree
before using one for the other. The identities alone do
not determine the grant from the physical lookup.

A deadline here is a **processed** issue. For instance
[`tickSign`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverTrace.lean#L85-L102)
does nothing when the remaining sign count is zero. In contrast
[`grantView` and `revealed`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServicePanel.lean#L116-L145)
can describe a proposed view at a state headed by a sign.
To use the post-lookup assertion about such a view one must
establish that this sign is processed or mask the proposal
when the step is stopped. Neither §2 nor the recursion for
`publicSet` grants a new helper merely on inspecting a possible
continuation.

### 5.2 The current demands

For a present v at p with ticket t, write
`α=b₀(t), β=b₁(t)` and `o=o(t)`. With the actual successful
opening of Lower inputs §5, the two lower demands from this
local view are

```
(o,.inl (α,1−β,D₁(t)))               always
(o,.inr (1−α,D₀(t)−1))               if D₀(t)>0.
```

They are in `G({t})` by the primitive sends. At zero use the
opposite half's fixed endpoint. This needs the fixed data to
contain the actual examined endpoint. The active quarter nonce
is the selected **index**, which must also be supplied by the
common menu data. It is not a request for the label at degree 7.
Away from this local view the other 45 lower fields are precisely
the exterior primitive values of t, one active guard and 44
mates. Supply them at the same deadline. Use the fixed path
data, upper fields, salt and packing specification for the
other bytes. Thus under these inputs the lower portion of
this payload can be evaluated from the current issue alone
and common data. Recomputations discarded by the signer do
not occur in that expression. The field formula is conditional
on the actual branch. A branch returning an absent or detached
response needs its own common rule deciding when to take it.

In particular, given those inputs, if the only use of this
local view in a present payload is through the displayed
coordinates, its value is unchanged on **any** view having
the same entries there. This is direct substitution, using
[`visible`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverPublic.lean#L21-L27).
It does not establish agreement between different tables at
those entries.

## 6. Information available to the service

### 6.1 A common-input criterion

Fix a local service and consider all the processed deadlines
sharing its grant input. This includes all parameters used to
construct that grant, as well as the history and message.
For each occurrence i let Rᵢ be its forward authorization at
the deadline, Lᵢ its already accumulated set, and Dᵢ the
coordinates required to be visible. Assume `Lᵢ⊆Rᵢ`. Regard any
single grant U for the class as a Boolean set. Then

```
closure(Lᵢ ∪ U) ⊆ Rᵢ   for every i    ↔    U ⊆ ⋂ᵢ Rᵢ.        (3)
```

The forward implication follows by enlargement. For the other,
Rᵢ is forward and contains the union. Monotonicity of closure
follows directly by comparing its quantified supersets.
Consequently a common grant meeting both the upper tests and
all the visibility requirements exists iff

```
Dᵢ ⊆ closure(Lᵢ ∪ ⋂ₛ Rₛ)    for every i.                      (4)
```

Use the intersection as grant for sufficiency. This is a
condition for one class with the prior sets given. A family
used along a run must maintain the prior-set hypothesis by
induction and be a permitted function of the supplied inputs.
For a bare union in place of closure use ordinary union in
(4). The criterion concerns visibility, independently of
whether the remaining payload is a common function of that
view and the other permitted arguments.

### 6.2 Two sufficient specializations

Use `Rᵢ=G(H')` and the local demands of §5.2. The following
two arrangements make H' the same throughout an input class.
Thus (3) and (4) hold with `U=G(H')`, also for the bare union.
Both give the equality of accumulated sets in §5.1.

* **Fixed function.** Fix O as part of the service parameters.
  From the history es take all previous `.issue m' _`, pair
  their messages with `O(m')` and use `O(m)` at the current
  issue. Apply §5.1. This defines a grant of type
  `History → Message → Owner × Coord → Bool` for this fixed O.
  By §2 it has the claimed value on the run, including for
  logged `.issue m' none`. It uses O only at the recorded
  messages and the current m. A comparison requiring one
  service uniform over varying hidden tables still has to
  justify its inputs.
* **Online.** Keep H for each place as auxiliary state,
  initially empty. Use the actual v returned by the current
  processed sign lookup, update H as in §5.1 and make the
  grant before the payload. This needs neither the rest of O
  nor a future query. For any two lists of options agreeing
  at all processed occurrences through this one, induction
  gives identical helper states and grants. In particular
  this realizes the fixed-function rule along every consistent
  transcript by §2. The state need not retain the opening
  order, provided the ordered history used elsewhere remains
  intact.

These are sufficient inputs for the lower release. In the
online version the lookup result is an input to the update
even if the signature subsequently fails. Supplying only
previous signature buffers does not implement that rule
without a proof of recovery.

### 6.3 What can use a constant current option

There is a useful local simplification for the sign evaluation
in [`Network.feed`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterMeterNetwork.lean#L33-L60).
It invokes the response with `fun _ => v` for the opening
function. Suppose the fixed-function rule in §6.2 is used
with this argument. In evaluating just the proposed view of
the **current** sign, the set built from the counterfactual
history at a given place is empty or the singleton projected
from v. Indeed every previous entry used for that set also
has v, and the proposed issue supplies v once more. Hence at
the current place for a present opening, the view has exactly
`G({t})` by §5.1. In the true run the view has a superset.
The two views agree on the coordinates in §5.2 if the selected
table entries there are the same. Use the last paragraph of
§5.2 to substitute one view for the other in the lower fields.
If the current opening is absent and the absent branch is
independent of these views, its response also agrees.

This establishes the sign substitution under the stated
dependence and agreement conditions, without reconstructing
the old helper set from a constant option. It says nothing
about using that constant for private reads. In
[`localView` and `portion`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServicePanel.lean#L65-L85)
the private read uses the earlier history alone, and needs
the actual earlier grants. For the full sign substitution
one also needs the same route, panel entry, branch decision,
exterior inputs and fallback on the two evaluations, or
separate equalities of their outputs. In particular the
other replacements in `feed`, of the digest table and tape,
are outside this local assertion.

### 6.4 Interface boundary

In [`Channel`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverTrace.lean#L20-L36)
only `payload` is given the sign option directly.
[`responding`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverSegment.lean#L25-L33)
copies `grant` unchanged. In the displayed `Network.rows`
definition the source is built before `responding` is given
the opening function. Also [`Common.choice`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceSpec.lean#L33-L49)
has [the route type](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServicePanel.lean#L51-L60)
with arguments es and m. These signatures do not by themselves
supply the fixed O of §6.2 to either a source or a route.
The constancy calculation in §6.3 applies when one actually
specializes the grant with the supplied opening function.

To use the existing interface unchanged, show that the
permitted source inputs already give the needed grant and
routing information, or establish (3) and (4) for the actual
classes and prove response agreement. An online implementation
can instead put the update between lookup and payload in
each use of the service and pass the same prefix state to
reads. That change would require corresponding synchronization
and pricing proofs. No theorem about an unchanged channel
with additional implicit information is being assumed here.

In either case the equivalence in §4 is independent of this
choice of service. For application to a kept path it remains
to prove provenance of all the tested marks at the appropriate
deadlines, exact agreement with the physical core and replies,
and the separate comparison for a signed point. The event by
itself neither fixes the submitted bytes nor pays for a path.

## 7. Structural checks

From `docs/reduction` run
[the check](scripts/Uniform2754WorkerThreeOpeningGrant.py) with
assertions enabled.

```sh
python3 -IB scripts/Uniform2754WorkerThreeOpeningGrant.py
```

The output on Python 3.11 and 3.14 was

```text
ranks 31020 parent sites 251909 join cuts 59072
guard words, cases, overlaps 165 326700 30 local coordinates 5152
```

For (1) vary each of the twelve mixed-radix components through
its range with the others all low or all high. For the site
rules check both children at every possible parent, separately
for each row and owner width. For the induction step of (2)
take both child disjunctions through their four Boolean inputs
and vary the primitive maximum and requested cut. At the guard,
each ordered pair of the 165 triples satisfying the bounds
has three single-helper site cases and four combinations of
other child support. The overlap count is taken before the
fourfold repetition. The local count is
`(16+32+64)·(2·7+4·8)`. These checks exercise the displayed
identities on structural inputs. They do not execute the
signing service or establish provenance on its runs.
