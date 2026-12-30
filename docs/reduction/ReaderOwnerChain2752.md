# Matching the menu chain to the verifier

In Retry.A5.Cache use nodeOf to copy the three 64-bit limbs of a
Signer.MenuChain.Triple into a Verifier.Unary.Node in the same order.
Use B for a natural serial base and W for BitVec.ofNat 64. For arbitrary
q, header H, input x, degree d and length n let
R = MenuChain.walk q H B d n x. The two identities needed are

    Unary.ordinary q H (W B) n (nodeOf x) = nodeOf R.1
    d ≤ n → Unary.ordinary q H (W B) d (nodeOf R.2) = nodeOf R.1

No bound on x or the size of the hash output is needed.

## One step

A one-block query is determined by words 0 through 7. Apply congruence
to packWords, using equality of summands on the range of length 8.
This matters for the default case of MenuChain.packet after index 7.
For a pair the eight words agree with RingPair.words on the copied
limbs by inspection. For a unary step set the right triple to zero.
Words 3 and 4 vanish and word 5 becomes the low left limb shifted
by 63, giving Unary.words. The serial W (B+256*n) is the verifier's
tag (W B) n by modular addition. MenuChain.unpack copies to Unary.decode
at radix 131 since the unsigned remainder has natural value equal to
the extracted limb modulo 131. All remaining shifts coincide.

## Descent

At zero the two claims are reflexive, with d necessarily zero in the
second. For n+1 let y be the unary answer at lane n. The first equation
reduces by the one-step identity to the induction hypothesis on y at n.
When d = n+1 the saved node is x so the first equation proves the second.
Otherwise d ≤ n and the saved node is exactly the recursive saved node,
so use the second induction hypothesis on y.

For spec the first input is the answer to the pair query and n = 7.
Thus if RingWalk's own base, header, row cap, serial and children agree,
its parent equals the loaded root. If instead the recorded mark agrees
and the sibling base and degree agree, its sibling unary chain also
ends at that root. The degree restriction follows at a physical birth
from the menu call precondition. It must either be retained or obtained
from the independently recovered verifier digit bound.

## Mark representation

A record at p contains the words at p+24, p+32, p+40. These are exactly
the three components of load at p+24 by associativity of word addition.
The natural value of their concatenation is low + 2^64 times middle
+ 2^128 times high. The two additions are carry-free since each limb
is below 2^64. Taking the low 64 bits at offsets 0, 64 and 128 therefore
returns the three original words, i.e. Unpack.node of that value is
nodeOf of the loaded mark.
