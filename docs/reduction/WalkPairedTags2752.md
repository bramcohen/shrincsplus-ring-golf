# Paired tags after the broad Walk envelope

Applies to steps 1 through 6 of WalkBill with h=6, α=5 in
SourceRankEnvelope2752 at 16e20263b. It changes no price. Leave
narrow terms, stage seven, the hot rule and panel fees untouched.

## The collision at full survival

Fix the width, step, c and one post-admission panel (x,tx,rem,tr).
Write a,b,f for the three nonnegative scalars B(c,F) of the envelope
in ordinary zero, ordinary one and fresh mode. Align denominators
including any fresh scale. For s<c the broad projection has the
following support by SourceBroadClasses2752. In incoming zero the
two empty tags 0,1 are common to outgoing bits for ordinary mass.
For fresh mass they are present only at outgoing one. The nonempty
tags 2,3 for input zero are common to both outputs and fresh.
Input one has only nonempty tags, common to both outputs. Taking
the coordinate maxima over the same splits preserves these
identities, since the ordinary and fresh cases use the same rank
book and scale at fixed split. Disabled starts still contribute zero.

Define E,N,J to contain the two empty input-zero, two nonempty
input-zero and two input-one envelope coordinates respectively at
each s<c. Append to E the **maximum of the sum** of all four scaled
input-zero coordinates at c, then a zero. Append two zeros to N.
Append to J the maximum of the sum of both input-one coordinates
at c, then a zero. Let U be the maximum of the sum of only the
two input-zero nonempty coordinates at c. All these sums are made
before taking their maximum because the output tag resets to zero.
For example splits with empty and nonempty values (1,0),(0,1)
give 1 after reset, whereas the sum of separate maxima would be 2.

Compute

    X = (a+f) E
    Y = a E
    Z = (a+f) N + b J.

For s<c use X for the first two tags of outgoing one and Y for
outgoing zero. Use Z for the last two tags of both. At index 2c
the sole tag of outgoing one gets X+Z, and outgoing zero gets
Y+Z+fU. This follows immediately by expanding the three mode
contributions. At s=c the fresh zero-output case has precisely
the nonempty terms and needs its own U. The following is the
pointwise integer identity at the reset, with h the outgoing bit.

    theorem reset (a b f E J U : Nat) (h : Bool) :
        (if h then (a+f)*E else a*E+f*U) + b*J =
        a*E + b*J + f*(if h then E else U)

Split h and distribute. At other indices the same distributivity
gives the stated pairs. Keep the original state keys and divide
by the common scale only after the exact integer sums.

For a packed product use a common base R strictly larger than
(a+b+f) times the maximum of all entries and U, taking zero for
the maximum of an empty list. For Z and either separate product
each digit is below R by monotonicity. Multiplication distributes
over the digit sum, so division and remainder at each slot recover
exactly the three vectors. Add the reset components after unpacking.
Use a shared upper bound on the scalar sum if caching across panels.
Keep the upward comparisons to the original rational envelope.
If regrouping a rounded evaluator changes its bounds the stored
ceilings still have to pass.

## Counts

Run python3 -I -B docs/reduction/scripts/WalkPairedTags2752.py.
Digest 9ee7fa61d0c3302c4bf088ca561438c1e2e58884a91ebbdabf68745cd03ae88f.
The script also exercises 32913 synthetic assignments, including zero
masses and competing full-survival terms.

Ordinary dense panels number 186484 for one width and step. Fresh
tags are bits, with zero reset, so the corresponding count is 50876.
M₁=0. Step one needs only X and the N part of Z on fresh panels.
Each of steps 2 through 6 uses three paired products on ordinary
panels for X and the two terms of Z. When f=0 copy X to Y. Only
on fresh panels is a further Y needed. All six steps allow one
scalar reset correction per fresh panel. Across the three widths
this is 3·(15·186484+7·50876)=9460176 paired products and 915768
scalar corrections. No assumption that a positive-x fresh tag is zero.

Replace the 1208.41632 s broad model in LowBillROI entirely. At
45 μs per pair and 10 μs per correction twice this costs 869.7312 s.
At 60 μs the saving drops to 54.87984 s. No extraction, cache setup
or narrower-tag credit is claimed. Require a paired-width timing test.
Allow 14000 B for packing and scale proofs and 12000 B for the
mode and reset argument. Do not add the old R saving again.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 11.6.3 W17.PT | 3 | astra-w17 | WalkPairedTags2752 after RP, paired rate sensitivity | 0 | +26000 | −338.685120 |
| 11.6.3 W17.DR | 3 | astra-w17 | Existing 11.5.4.1 DirectRearShare2752 26816045e on D threshold 5 | 0 | +22000 | −427.659394 |

DR is a cross-reference only. D changes the open prefix from six,
while DR keeps the **terminal** fine threshold five. Its counters
remove 5779181 redundant products per pass on the 14246888-site
terminal model still in TR1. Do not stack with the alternative
fine sweep. The resulting G4 proxy is 1927.738418 CPU s.
