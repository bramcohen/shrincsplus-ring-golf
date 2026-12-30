# Shared words for fresh Walk prescriptions

At blocks b=2,…,6, a positive-numbered prefix state at k+x>9 is
zero by the definition of WarmCore.Intake.Light.clip. This guard
is on k+x, independent of y,z and every mark. Thus at all these
indices the value W of RetainPacked2752.mass s (b−1) equals
s.old (b−1) k. The state term at b=1 is instead the root, so
do not apply this identity there.

## Direct sampling and the constant case

Write d=q−k−x−y with natural subtraction and bits=198+14(d+y).
Let R=2^bits, H=R^(q+1), u=2(den/4096), a=num. Write

    B=1+uR+uH,  G=1+2uR+uH,  F=1+aR+aH,
    X(z,t)=W(w updated to z,tz=t) mod 2^192.

Let T₀=X(0,0). The AgeWords.foldAge recursion is

    T_{z+1} = F T_z + B^z (B X(z+1,0) + G X(z+1,1)).

Indeed slot at any scalar x is that scalar times slot at 1 by
distributivity and the shift formula. By Sweep.store_eq and
Reuse.encodeSample, the sample of oldStore at z,t is X(z,t) for
z≤d and t≤1. Induct on z≤d keeping the original store length
d+1. This justifies the displayed recursion with direct calls to
X and without constructing oldStore.

When all X equal C=s.old (b−1) k mod 2^192, write T_d=C U_d,
where U₀=1 and U_{z+1}=F U_z+B^z(B+G). This follows by induction,
including when C=0. Equivalently U_d=F^d+(B+G) sum_{i<d} B^i F^(d−1−i).
Put m=min(y,ty) and multiply by (1+uH)^(y−m)(1+2uH)^m.
This factor is independent of C. The exact youngWord is therefore
C times a single reusable word indexed only by q,b,width,d,y,ty.
All these identities precede digit reads, so they do not rely on a
no-carry bound or on a hypothesis W<2^192. At d=0 the unused
sample at z=0,t=1 contributes nothing.

Substitute these words inside the existing youngList enumeration
before keep. The entry state must retain k,x,tx, even when the
arithmetic ignores them. Function extensionality gives equality of
the two lists. In fastRun use induction on the step count and this
list equality. There is no new requirement on rank or continuation.

## Cost before Lean

For q=6,…,28 sum (1+[x>0])(1+[y>0]) over k+x+y≤q. Of 125994
words per block and width, 73530 have k+x>9. These have only
2470 distinct (q,d,y,ty), since q−d−y≥10. They would otherwise
sample 372666 pairs, summing d+1 with the same multiplicity.
With reuse of each U word and its y factors a 1 ms word cost
would correspond to 2.47 s plus 73530 scalar products per block
and width, against 73.53 s on this part alone. This is a scale
estimate pending a kernel timing of the constant case. The
remaining 52464 words can use direct calls to X. Estimate 6–13 kB
of source for the two cases and list substitution. This concerns
the fresh prescriptions only. It makes no claim that the ordinary
Walk states satisfy the clip guard.

### Kernel arithmetic probe

Use q=24, x+k=12, d=9, y=3, ty=1, bits=366, u=2 and a=1.
Take the 32 constant values C=2^132+17i+3 for i=0,…,31.
Read the residue of their word sum modulo 2^366−1. At R=H=1
the scalar multiplying sum C is

    (3^9 + 12 (5^9−3^9)/2) 3² 5.

The kernel checked all three residues without axioms. The original
store plus packed calculation took 64.2 ms, directAge 42.8 ms,
and the factored calculation 2.82 ms. Sampled process-group peaks
were 457392128, 433242112 and 428834816 bytes respectively.
The factored test uses one syntactically shared word. This measures
reuse within a profile, excluding setup evaluation and rank costs.
