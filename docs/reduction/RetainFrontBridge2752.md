# The front layers as natural recurrences

The front component of [the shifted menu](../../src/Uniform2754ChainRadiusProofJointShiftLightMask.lean)
can use the same fuel induction as the [rear menu](RetainRearBridge2752.md).
Three price functions suffice. They describe the first near strip, the
first far strip and every active subsequent slot. No recurrence
needs to be evaluated to prove this identity.

## Estimate

The [replay](scripts/RetainFrontBridge2752.py) compares the formulas
below with the original interval enumeration. It checks 80 heights
over four first-slot choices, two strips and three possible later
slots. The first slots have 1,576 positive-credit positions in
aggregate. Across all cases there are just 14 distinct pairs of
nonzero price fields. In the small branch padding is 170. In the
large branch use $\max(104,32+6(q-1))$. Neither branch changes
padding according to the input degree.

## Positive credits in the two strips

At depth $k$ let $H_k=2^{9-k}$. The clipped interval size on
$[a,a+W]$ at position $x$ is the positive part of
$$
 \min(a+W,(2x+1)H_k)-\max(a,(2x-1)H_k).
$$
The near pair $(a,W)$ is $(0,512)$ and the far pair is $(512,256)$.
Only depths one through eight occur in the first slot. At positive
depth $a=2H_k L$ with $L=0$ near and $L=2^{k-1}$ far. Subtracting
$a$ from both bounds reduces the formula to the interval $[0,W]$
at $x-L$. Except at far depth one, $W=2H_k M$ with
$M=2^{k-1}$ near and $M=2^{k-2}$ far. Outside $[L,L+M]$ the
clipped size is zero. The endpoints have size $H_k$ and the
interior has size $2H_k$. All these positions belong to the
allowed offset domain. Near the right endpoint is $2^{k-1}<2^k$.
Far the left endpoint is positive and the right endpoint is
$3\cdot2^{k-2}<2^k$. At far depth one the only allowed position
is one and its size is 256.

Fix $1\le j\le7$. A positive credit $v_j=H_j-2$ therefore
occurs at depth $j$ on the endpoints and at depth $j+1$ on the
interior. Conversely every positive credit is such a $v_j$.
Strict decrease of $H_j$ gives uniqueness of these depth indices.
At the interior depth the count is $2^j-1$ near and $2^{j-1}-1$
far. The latter vanishes at $j=1$. At the endpoint depth the
count is two, except for far $j=1$ where it is one. The near
endpoints contain offset zero. None of the other three position
types does.

## Exact prices

For the first slot $d$ the absolute time parameter of the repeated
fee is $28+d$. Its two possible delays are 9 when the offset set
contains zero and 10 otherwise, since $44-(29+d)\ge12$. The
false fee counts positions. The true fee uses one term per
nonempty depth set. With $f$ equal to one for far and zero near,
write $b=2^{j-f}-1$ and $a=1$ for far $j=1$, $a=2$ otherwise.
The two fields after scaling by 1024 are
$$
 A=1024(a+b),\qquad
 B=2^{j+1-f} + [b>0]2^{j+1}.
$$
The fresh fields vanish. The far anchor has support $\{0\}$ at
depth zero, giving $(1024,2,0,0)$.

An early slot after the first has the full rear catalogue at depth
cap 8 with the earlier time $28+i$. Its delays are again 9 and
10. For positive bands $H_j-2$, $0\le j<8$, take the first two
natural rear fields with slot parameter zero. This gives the near
formula for $j\ge1$, and the extra pair $(1024,2)$ for $j=0$.
The fresh fields again vanish. Each supporting set contains an
endpoint ticket. The scaled maximum and exact ceiling lemma from
the rear calculation identifies the increment with these fields
in ordinary mode, even at degree zero.

## Recurrence and roots

For the first recipe the seven positive heights in descending
order start at 254 and end at 2. The list of eligible heights
at any one of them is the suffix from that height, because
the fixed level set is their union with zero. Its predecessor
is the next list element, with zero after the last. This is the
same supremum argument as for the rear catalogue. Use policy
index $d$ for both strips. For an early slot use index $4+i$,
the eight heights starting at 510 and the rear band argument.
The same action lemma applies in both cases. All roots are at
most 512 by truncated subtraction. The cook induction therefore
gives equality for arbitrary base rows and both modes of pricing.

Fix $q$, the cap word $z$, the first slot $d$, count $k$ and
shift $\mu$. Use the natural window from the rear invoice identity.
The first root at width $W$ is
$$
 W-\operatorname{window}(7-d,W)-2q-k(2^{d+1}-2)-\mu 2^{d+1}.
$$
Indeed $29+d+10<46$, so the near residual is this window. The
far formula already uses it. The other slots have indices $i>d$
belonging to the mask, in increasing order. Their roots are
$$
 512-\lceil\operatorname{window}(6-i,1024)/2\rceil
     -2q-q(2^{i+1}-2)-\mu 2^{i+1}.
$$
Here $35-(29+i)=6-i$, the depth cap is eight and the loss is two.
All displayed subtractions are natural.

Fold the other slots from right to left starting at the unit row.
Each step is the natural cook on its level list at fuel 521. By
list induction this is the original stack. Apply the two first
cooks to that same result. The near contribution is its cook
unchanged. For the far contribution apply the anchor increment
once and multiply by $2^{32}$. Add both rows pointwise. This
recovers the shifted initial rows at $\mu$. Setting $\mu=0$
recovers the original unshifted rows because all extra charges
vanish. With count $k=q-b$ and group $r$, take the pointwise
maximum over $\mu=r+t$ for $0\le t\le\min(r,k-r)$ using natural
subtraction. The zero group has just $t=0$. This form also handles
$k<r$ where the defining range still contains zero. At the two
requested indices read the middle coordinate zero.

## Proof cost

Use one clipped-width lemma with the two endpoint products fixed,
one exceptional depth-one equality and an interval cardinality
identity. At a positive credit the depth sum has at most two
members and the anchor has one. Reuse the previously proved
cook induction with its policy, iteration and scale lemmas.
It suffices to compare the fixed eight-element level set once,
or prove the suffix property by interval membership. Keep the
stack induction, shift supremum and price functions symbolic.
No check needs to enumerate masks, 521 fuel steps, all 512
residuals, or whole output rows. The bridge is independent of
the eventual choice of evaluator for numerical certificates.
