# The stage chain on transcript fibers (CERT.3.2.7, shared with the fresh case)

This is the induction of SignerReplayPrice2752.md, section "Conditional
cost of the remaining stages", on an abstract finite table space. It is
the common core of `htail_fiber` (the fresh tail after a shared prefix) and
of `hfresh_w` (a wholly fresh selection). The Lean is
SignLogCapMomentChain2752. It uses only Mathlib.

## Setting

X is a finite type (the tables) with the uniform mean 𝔼. There are N
stages, numbered n = 0, …, N − 1 in execution order. For n ≤ N:

* `τ n : X → T` is the transcript on entry to stage n. `τ 0` is the
  incoming transcript (for a shared scan, the post-prefix transcript).
  Transcripts refine: τ (n+1) x = τ (n+1) y implies τ n x = τ n y.
* `reach n x`: stage n is entered. For a stage n < N, `S n x` says it
  passes, `F n x` says it fails, and `C n x` is its charged blocks.
* `Q n x ≥ 0`: the remaining quote from the entry of stage n. It is R
  raised to the blocks charged from there, times the value at the stop.

Here R ≥ 0, v ≥ 0 is the value after a failure, and Yout ≥ 0 bounds the
quote after the last stage (the successful output).

## Hypotheses

1. Step. For n < N and reach n x:
   Q n x ≤ [S n x] R^(C n x) Q (n+1) x + [F n x] R^(C n x) v.
2. Reach. reach n x and S n x imply reach (n+1) x.
3. Measurability. On a class of τ (n+1), the values of reach n, S n and
   C n are constant.
4. Laws. For every class c of τ n:
   𝔼 [τ n = c ∧ reach n ∧ S n] R^(C n) ≤ A n · 𝔼 [τ n = c ∧ reach n],
   𝔼 [τ n = c ∧ reach n ∧ F n] R^(C n) ≤ f n · 𝔼 [τ n = c ∧ reach n],
   with A n, f n ≥ 0. These are the fresh physical indicator laws. They
   are separate obligations and are not proved here.
5. End. reach N x implies Q N x ≤ Yout.

Define Y N = Yout and Y n = A n · Y (n+1) + f n · v. All Y n are
nonnegative.

## Claim

For every n ≤ N and every class c of τ n:

  𝔼 [τ n = c ∧ reach n] Q n ≤ Y n · 𝔼 [τ n = c ∧ reach n].

## Proof

Downward induction on n. At n = N this is End, taken pointwise.

For n < N, by Step the left side is at most

  𝔼 [τ n = c ∧ reach n ∧ S n] R^(C n) Q (n+1) + v · 𝔼 [τ n = c ∧ reach n ∧ F n] R^(C n).

The second term is at most v f n 𝔼 [τ n = c ∧ reach n] by the F law.

Split the first term over the classes c' of τ (n+1). Fix c'. If no
point of c' satisfies the event G = (τ n = c ∧ reach n ∧ S n), then G is
false on the whole of c' by Measurability and Refinement, and the
c'-part is 0. Otherwise take y in c' with G y. Then G holds on all of c'
and C n = C n y there. By Reach, reach (n+1) also holds on all of c'. So
the c'-part is

  R^(C n y) · 𝔼 [τ (n+1) = c' ∧ reach (n+1)] Q (n+1)
    ≤ R^(C n y) · Y (n+1) · 𝔼 [τ (n+1) = c' ∧ reach (n+1)]      (induction)
    = Y (n+1) · 𝔼 [τ (n+1) = c' ∧ G] R^(C n).

Summing over c' gives Y (n+1) · 𝔼 [τ n = c ∧ reach n ∧ S n] R^(C n). By
the S law and Y (n+1) ≥ 0, this is at most
Y (n+1) A n 𝔼 [τ n = c ∧ reach n]. Adding the two terms gives
Y n 𝔼 [τ n = c ∧ reach n].

No independence between a pass and its charge is used. The charge is
fixed on each outgoing class, as in the paper.

## Use

For a shared scan at stratum s, stage 0 is the fresh stage s that
starts at `prefTime` (SignLogCapMomentPrefix2752). Then come the lower
stages, the owner, and the output as the end. Q 0 is
R^(tailCost) · V(live (i+1)). For a wholly fresh selection the chain
starts at stage 3. The width enters only through A, f at the owner, as
the affine form s_aff z_w + u_aff (`width_affine_mean`).
