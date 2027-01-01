# A closed formula for the rear menu and a proof by recurrence

For both rear radii, replace reduction of the catalogue and the policy
tree by a single symbolic identity on row functions. The target is the
pair of functions [finalRows](../../src/Uniform2754ChainRimStack.lean)
and [finalRows4](../../src/Uniform2754ChainRadiusProofJointShiftBack.lean).
Use the natural loops in [WarmCook](../../src/WarmCook2752.lean).
The slot list for radius two agrees with the rear schedule in
[WarmSource](../../src/WarmSource2752.lean) when equipped with the
cap word, policy and flag of the given load. Radius four requires
different fields, specified below.

## Size and checks

At one slot a list of at most eight positive heights suffices.
The four slots together have 30 heights. Each height has at most two
tickets in the catalogue after its image operation removes duplicates.
The [replay](scripts/RetainRearBridge2752.py) compares the 60 sets of
fields for the two radii with the independent enumeration, checks
1,020 padded totals below $2^{21}$ and tests monotonicity on 1,656
invoices for loads 6 through 28. These are estimates and consistency
checks. The argument below uses no hypothesis about computed rows.

The first two direct groups and their packed stream counterparts
each exceeded the local 8,000 MB ceiling. Do not evaluate either
recurrence on a closed input in the proof of this bridge.

## Catalogue geometry

Number the slots by $d=0,1,2,3$, with policy index $8+d$ and time
$t=33+d$. Set $J=8$ for the first two slots and $J=7$ for the last
two. Write $L=2^{9-J}$ and $H_j=2^{9-j}$ for $0\le j\le J$.
At depth $j$ the allowed integer positions are
$0\le x\le\lfloor 2^j/2\rfloor$. The clipped width is
$$
 \min(512,(2x+1)H_j)-\max(0,(2x-1)H_j).
$$
At depth zero the sole position gives width 512. At positive depth
the two endpoints give $H_j$ and the $2^{j-1}-1$ interior positions
give $2H_j$. The catalogue stores width minus two. Since $H_J\ge2$,
the credit at depth cap $J$ is exactly the width minus $L$.

It follows that the descending list of positive credits is
$v_j=H_j-L$ for $0\le j<J$. Each is witnessed by the left endpoint.
For a fixed $v_j$ the supporting tickets are precisely

* the endpoint ticket at depth $j$, with option count one at zero
  depth and two otherwise, containing position zero,
* the interior ticket at depth $j+1$ when $j>0$, with option count
  $2^j-1$, excluding position zero.

Indeed $2H_k=H_j$ forces $k=j+1$, and depth one has no interior
point. Positions of the same kind and depth have identical stored
tickets. The option count belongs in the false fee only. Summing
the true fee once per position would overcount. Strict descent makes
the suffix starting at $v_j$ exactly the live bands there. Its next
element, or zero at the end, is the supremum of the lower heights.
The maximum is $v_0$. No positivity property of the zero-credit
tickets is needed.

## Four fields

At depth $k$ with option count $m$, let $u=9$ for an endpoint and
$u=10$ for an interior. For radius two put $g=9$, and for radius
four put $g=8$. Define
$$
 A=1024m,\quad B=2^{10+k-\min(u,11-d)},\quad
 W=\begin{cases}
 0&4+d+k<g,\\
 2^{\max(0,11-\max(g,1+d+k))}&\text{otherwise}.
 \end{cases}
$$
Add $(A,B,AW,BW)$ over the one or two supporting tickets. Denote
the result by $(a,b,c,e)$. The first two components are exactly
1024 times the two menu sums. This follows by substituting the
option count and the two delays in the repeated fee. The last
two components follow by multiplying by the first charge for the
interval $[1+d+k,4+d+k]$. The fresh sum is divided by 2048 in
the pair and multiplied by 2048 in the integer conversion, so these
factors cancel. Every exponent in $B$ is nonnegative. All four
scaled values are natural, hence absolute values and upward ceilings
in the conversion leave them unchanged.

For input degree $n$, let $p=12$ when $n=0$ and use the ordinary
padding otherwise. This padding is 104 in the low region and
$\max(104,32+6(q-1))$ in the high region. Scaling the padded maximum
by a positive constant commutes with taking the maximum. Thus the
ticket for a push has fields
$(\max(a,pb),b,\max(c,pe),e)$. This proves the transfer identity
with the natural increment using the fresh mode. At output degree
zero both sides vanish. At degree $n+1$, expand at the two remaining
indices and split on whether each index is zero. The surviving
summands are identical up to associativity.

For radius two the formula also computes the fields from
[WarmMenuFields](../../src/WarmMenuFields2752.lean). Filter the
widths at each depth by $v_j$. Only the two depths just identified
can have a nonempty filter, and the edge test distinguishes them.
For radius four use the same levels and replace the threshold 9 by
8 in the first charge. Keep the endpoint delay 9 in both cases.

## Matching the recurrence

Fix a recipe, a base row function $E$, a mode and the ordered levels.
For every suffix let its height be the head credit, or zero for the
empty suffix. Require the live bands to be the set of its distinct
credits, the down step to give the tail height, each increment to
equal the transfer above, and a positive head to carry the policy
word for its slot and height. At zero height require a draw with no
bands. The preceding calculations and the definition of the guide
supply these premises.

For all fuel values and residuals $r\le512$, the ticket cook at
that height equals the natural cook on that suffix. Induct on fuel,
generalizing the suffix and residual.

1. Zero fuel returns $E$. At positive fuel, zero residual also
   returns $E$. With a positive residual and empty suffix the draw
   over the empty set gives the zero row.
2. At a positive height $h$, the policy action lemma identifies
   the two bits at $2(r-1)$ with draw and split, and excludes both
   being set. A stop returns $E$ in both definitions.
3. For a draw, rewrite the finite sum as a list sum using distinct
   credits. At credit $v$ use the induction hypothesis at $r-v$
   with the same suffix. The weight equals
   $\lceil 2^{32}\min(v,r)/r\rceil$ by the shift identity. Apply
   the transfer identity to each summand.
4. For a split put $c=\lceil r/h\rceil$. Positivity gives $r\le ch$,
   so the guarded sum ranges from zero through $c$. At multiplicity
   $m$ the induction hypothesis uses the tail with residual $r-mh$.
   When $r\le mh$ this residual is zero and both branches return
   $E$ before applying the pushes. The two iterations of the same
   map agree by induction on $m$ (both are its $m$th iterate).
   Induction on $m$ also gives the factorial identity. The weight
   on both sides is $\lceil 2^{32m}/m!\rceil$. Finally sum these
   equalities, using the list of consecutive indices for the natural
   terms. Reversing the order of addition preserves the exact sum.

All subtractions of residuals are truncated at zero. Every recursive
call stays in the policy range. There is no induction over closed
policy tables.

## Roots and the four slots

For a cap word $z$, the natural window equals the original window
by induction on its depth. At zero use the cap digit. At a successor
combine the two minima when width is at most 1024, and otherwise
drop the extra minimum with the width. At $t=33,34$ the deducted
residual is $(\operatorname{window}(35-t,1024)+1)/2$ rounded down.
At $t=35$ it is $\operatorname{window}(1,512)$ and at 36 it is
zero. If $l_n=2^{9-\operatorname{depth}(32,d,n)}$, the rest of
the deduction is $q l_n+n(2^{d+1}-l_n)$ with natural subtraction.
These are the natural invoice parameters. The loss is nondecreasing
in $n$. For $i\le n\le q$, increasing the loss at fixed $i$ can
decrease the second summand by at most $i$ times the increase,
which the first summand covers. Raising $i$ to $n$ then only adds
a nonnegative amount. The invoice is therefore nonincreasing, so
the infimum over counts through $n$ is its last value.

Take a four-bit mask and a limit at most $q$. The special first
position branch applies exactly to singleton masks 4 and 8. Use
the limit for their root and $q$ for every other active slot.
Give absent slots root zero. The preceding recurrence identity
applies at fuel 521 and roots at most 512. Fold from slot 11 down
to 8, starting at the unit ticket. An absent slot is the identity.
For a singleton the fold contains just the one nontrivial call.
Otherwise deleting zero-root calls leaves the membership list in
the original order. Induction over this list proves equality of
the entire row functions, simultaneously for every coefficient.
At radius two the schedule equality transfers this to the existing
natural stack. At radius four apply the general cook equality to
the changed fields before using any schedule-specific estimates.

## Cost of the proof

Split the argument into the geometry, field scaling, push,
iteration, draw, split, cook, invoice and slot lemmas. Each proves
an identity of functions. A proof for one generic increment has
one zero-degree case and four successor cases. The cook induction
uses three actions plus the empty, zero and base cases. For the
catalogue, the partition has two endpoints and one interval, with
a separate depth-zero case. Prove its cardinality by interval
length. Rewrite the price sum using the two supporting tickets.
This avoids enumeration of positions, residuals, 521 steps,
masks, widths and coefficients in the kernel. The only numerical
splits needed for the field formulas are the two radii and the
top-depth choice. Preserve the cap word and policy as parameters
until the outer identity. This proof supplies a conversion to a
natural recurrence. A separate certificate still has to evaluate
or bound that recurrence.

## A suffix invariant for the induction

Let $H$ be the set of all credits, including any zero. At a suffix
with exclusive upper cut $b$, take $F=\{v\in H:v<b\}$.
Maintain that the descending list contains each positive member of
$F$ exactly once and no other value. If the list is empty then
$\sup F=0$ in the naturals, the active bands are empty and the
height-zero rule is a draw. Otherwise the leading value $h$ belongs
to $F$ and bounds every other member by strict descent, hence
$\sup F=h$. Every positive member of $H$ through $h$ lies below $b$,
so the active bands are exactly the list entries. Removing $h$
gives the same invariant with cut $h$, since $h<b$. The down step
in the recipe is the supremum at that cut. Start with cut
$1+\sup H$, which retains every credit. This argument uses one
empty case and one cons case. Its proof size is independent of the
number of policy words and ticket coefficients.

## Implementing the mask selection without a case table

Use the ordered sublist of $[0,1,2,3]$ consisting of the active
positions. Its head option is the first successful membership test,
as follows by induction on the original list. Every mask element
occurs in the sublist and the sublist has no duplicates. If it is
nonempty with head $i$, the assertion that all elements equal $i$
is equivalent to its tail being empty. A nonempty tail would contain
another element equal to $i$, contradicting distinctness. Thus the
limit is used precisely for a one-element list whose index is at
least two. At that list length the tail is the unit row, so the
special case agrees with an ordinary fold that uses the limit as
its count. The zero-length case returns the unit. The remaining
case always uses the load. This needs only three list shapes and
one comparison, independent of the mask. The same proof works
for the two radii with a common argument for the ticket push.
