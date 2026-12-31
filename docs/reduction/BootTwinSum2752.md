# One induction for both lower heap sums

In SignLogHeapSchedule2752 move pair above cap_sum and leave the statements,
including nonroot_squares, unchanged. Replace just the two cases bodies.
Use these local declarations in the same namespace.

    def Both (l : Layer) (n a c q : ℕ) : Prop :=
      (∑ j ∈ Finset.Ico (2*a) (2*n), capacity l j) = c ∧
      (∑ i ∈ Finset.Ico a n, pair l i) = q

    theorem peel {l : Layer} {n a c q : ℕ} (b v d e : ℕ)
        (ab : a ≤ b) (bn : b ≤ n)
        (hc : (2*b-2*a)*v+d = c) (hq : (b-a)*(v*v)+e = q)
        (tail : Both l n b d e)
        (block : ∀ j, 2*a ≤ j → j < 2*b → capacity l j = v) :
        Both l n a c q

    theorem joint (l : Layer) :
        Both l (count l / 2) 1 (total l) (squares l)

Split the first sum at 2*b and the second at b by split, with doubled
inequalities by monotonicity. Apply flat with block for the first. For
a ≤ i < b the index 2*i belongs to the doubled block. Unfold pair and
rewrite the odd capacity by the reverse of twin_cap. Applying block at
2*i gives v*v, hence flat computes the second prefix. Substitute tail.1
and tail.2 respectively and finish by hc and hq. This uses no subtraction
of a larger residual from a smaller total.

For joint take cases on l, changing n,c,q to the literals in the
generator. Each printed line after the layer number supplies b v d e in
order. Refine peel b v d e (by decide) (by decide) rfl rfl ?_ ?_ with
the recursive goal first. End each chain at a=n with both sums empty
and c=q=0 by simplification. All postponed block goals use the same
intro j lo hi and simp (disch := omega) only [capacity,schedule,if_pos,if_neg]
as the old capacity proof. In particular retain the two adjacent value-81
blocks of ht1. The square result is (joint l).2. For cap_sum use
(joint l).1 after cases on l so 2*(count l / 2) reduces to count l.
Use a single heartbeat scope for joint, subject to replay.

## Reproduction and price

Run python3 -I -B docs/reduction/scripts/BootTwinSum2752.py on the frozen
signer directory of SignerBypass2752. Output SHA256
6609bf8e09a360bb6570792135eade4eaaf92bef2211c0d4d9c51468b9b48c1c.
The script checks all 29 adjacent blocks against the separate square
proof and checks both residuals close for all three layers.

The module survives the 58 bypasses. Neither body is terminal. Exclude
headers, imports, statements, comments, prints and all whitespace in
the replaced regions. Drop periods and even entire twin_cap tokens
to avoid credit for name shortening. No other label in names.tsv is
charged there. This leaves 9165 B. Budget 29 × 90 B for applications,
2000 B for Both and peel with its proof, and 990 B for joint scaffolding,
projections and prints. Paper estimate only. The same 29 interval proofs
remain, while 29 others disappear. No timing credit pending elaboration.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δs |
|---|---:|---|---|---:|---:|---:|
| 10.9.1 W17.BTS | 3 | astra-w17 | BootTwinSum2752 paired residual induction, paper | 0 | −3565 | 0 |
