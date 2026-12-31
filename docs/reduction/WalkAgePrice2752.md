# Larger-load comparison for saturating old ages

Apply [WalkAgeCaps](WalkAgeCaps2752.md) at q=22 with the
same rank, hot and tag conventions. The price comparison
is made against 10651948268 billionths of one μG for the three
widths. The trial uses a common input and reuses the prepared
panels across policies. The terminal cache is cleared on each
policy change. All seven load-12 lines were reproduced byte
for byte with this scheduling. The ordinary single-policy
driver gives the following reproducible command using the
same tree at 16e20263b.

    python3 -I -B docs/reduction/scripts/WalkAgeCaps2752.py "$tree/docs/reduction/scripts" 22 29,29,3 3,3,3 4,3,3 4,4,3 5,4,3 5,5,3 5,5,5

SHA-256 of the seven lines beginning with 22 and ending
in LF is
`5280e1a7141c66042b4e2149800e397be3bfc5ae184e4c25656af06a9622ecbf`.

| a,b,t | three widths | excess | keys across loads per output and mode |
|---|---:|---:|---:|
| 29,29,3 | 11584524952 | 932576684 | 949785 |
| 3,3,3 | 60759992496 | 50108044228 | 386426 |
| 4,3,3 | 27437828386 | 16785880118 | 419615 |
| 4,4,3 | 15018755917 | 4366807649 | 455565 |
| 5,4,3 | 13021360186 | 2369411918 | 487630 |
| 5,5,3 | 12002961068 | 1351012800 | 521826 |
| 5,5,5 | 11134388034 | 482439766 | 1500606 |

The first row leaves counts intact. At this load, choosing
5,5,3 instead removes 427959 dense keys at a cost of
0.418436116 μG. Moving further to 4,4,3 removes just 66261
additional keys and costs 3.015794849 μG. These key counts
span all loads while the costs are for **one** load only.
Use 5,5,3 for a combined trial. The smaller 3,3,3 option
already exceeds retained slack at this load alone relative
to installed prices elsewhere.

## Extension of the spare bound

The caution in [WalkWidthCharge](WalkWidthCharge2752.md)
concerning clipping can be removed for this specific model.
Define f_j on an upper path as the number of admissions from
factors whose variable rate is N_j/D_j. In particular an
ordinary spare given the saturated rate 1/2048 does not
count. At all steps f_j≤n_j. Through step three k,x are
still exact state coordinates, so

    f₂+f₃ ≤ k₃+x₃+n₃ = k₄+x₄+x₃.

If f₄>0 on an ordinary transition, y₄<a by the saturation
rule. Hence y₄=x₃, and the original proof gives total at
most q. If f₄=0, the step-three admission guard gives
k₃+x₃+n₃≤q directly. Later starts are covered by the
same zero convention. Fresh prescriptions at step four
have no earlier f terms. This proves the factor bound on
this projected model relative to **its own unmerged exact
rational price**. It does not justify applying the original
numerical increments to a modified price. The mode-specific
rank envelope and hot cap introduce no width-dependent rate
at steps two through seven and leave the count argument
unchanged.
