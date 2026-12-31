# Installed block marker and launch at the same exterior

This selects the integrated version of NonceGridBounds2752 at
5c2f51105. Keep its Ω₀, Us, B, w, b, star, M, I, L, ε and §4.7.3.9
proof. Use its aggregate pair as intermediate inequalities only.
The final declaration is ReaderGridPPop2752:38 at 339386afd1.

| Row | Owner | Stage | Risk | Evidence | μG | Δ B | Δ CPU s |
|---|---|---|---|---|---:|---:|---:|
| 4.7.5.1 | astra-w21 | 3 | med | Call selection below | 0 | 0 | 0 |
| 4.7.5.2 | astra-w21 | 3 | high | Expanded count below | 0 | 0 | 0 |
| 4.7.5.3 | astra-w21 | 3 | high | Row identity below | 0 | 0 | 0 |
| 4.7.3.7 | astra-w21 | 3 | high | Transport to allowance | 0 | 0 | 0 |
| 4.7.3.8 | astra-w21 | 3 | high | Sum of row identities | 0 | 0 | 0 |
| 4.7.3.9 | astra-w21 | 3 | high | Same tape equivalence at 5c2f51105 | 0 | 0 | 0 |

## Expanded count

Let Tg be the tag structure and P the compiled plan from
NonceGridBounds2752. The tag representation, finite nonempty
preparation type R and nonempty P.spare from P.hasSpare give the
instances for Tags.carrier_count in SignLogInstalledGridCount2752
at the auxiliary type R × Tables D × P.spare and N = Q−6.
The table type has a constant zero witness. By the definitions
of Template.space, Template.expanded.usable and ready this is

    (Fintype.card {o // ¬ B.usable o} : ℚ) =
      lostMass F Tg * Fintype.card Ω₀.

This is SignedRow.unusableMass rs Q sites b rep. The counting
lemma uses the entire pool with suffix and spare over each
ticket, including dead tickets. There is no dependence of
readiness on either key half. Use this equation for both
the 5.3 marker accounting and the final count. Keep ε = lostMass
F Tg even if a coarser upper bound was proved elsewhere.

## Transport to a block witness

Call the physical marker array in NonceGridBounds2752 K₀ and let
k be its triple sum over Ω₀ and both halves. From runPopulation
obtain hi and hk for this scalar. Aggregate hk does not imply hKb
for K₀. Even one exceptional exterior with positive marker cost
can be balanced entirely by the second exterior, as in
ReaderGateSuppliers2752 §5 at dd42e9cdd. The following argument
uses the freedom to choose a rational array at the placement call.

Write A = 119808, Dₑ = 3115008·2^40 and H = 2^128. At every
(o,i,j) put

    Kc o i j = (star o i j + A * M o i j + Dₑ * ind (¬ Us o)) / A.

Use ReaderAllowance.count Us star M. Multiplication by A > 0
cancels the denominator. Summing over both halves gives for
each o exactly

    A * ∑ i, ∑ j, Kc o i j =
      (∑ i, ∑ j, star o i j) + A * (∑ i, ∑ j, M o i j)
        + Dₑ * (H * H) * ind (¬ Us o).

Each half has H elements. The correction occurs on every dead
column even though star and M vanish there. Take the weak inequality
of this equality for hKb. Sum over o and use the expanded count
to replace the dead indicator sum. The last term is then
Dₑ·ε·(card Ω₀·(H·H)), exactly the aggregate correction. Comparing
with hk and cancelling A gives k ≤ ∑ o, ∑ i, ∑ j, Kc o i j.
Multiply by nonnegative A·floorQ and add the unchanged
card Ω₀·(H·H)/2^1500. Transitivity with hi proves hI_pop with
the new Kc. This operation has changed neither I nor any
physical row, fee, label, service, count or tape event.

In the installed namespace the following is the proof term at
the local definitions of NonceGridBounds2752, with sites and
inside specialized there. It uses the pair before applying
any population wrapper.

    have hε := SignedRow.unusableMass rs Q sites b rep
    have p : ReaderAllowance.Inputs Us star M I :=
      ReaderAllowance.inputs Us star M I hε hi hk
    let Kc := ReaderAllowance.count Us star M
    have hI_pop := p.1
    have hKb := p.2
    have hK := (ReaderAllowance.total Us star M hε).le

The implicit k is the physical marker total. The three supporting
lemmas row, total and inputs are already written in
Uniform2752NonceAllowance and Uniform2752NonceReaderInputs
at 16bdc0301. Use hK only where an aggregate consequence is
needed. This proof requires the actual grid and §5 inputs of
NonceGridBounds2752 and leaves their validation status unchanged.

## Call selection

Use gridBounds_of_place_pop at ReaderPopulation2752:209,
whose line 287 applies the block theorem with count, hI_pop,
hKb and hL_pop. It accepts the freely chosen Kc. Line 146 in
installedPath2752_place_assembled_pop is a different sufficient
construction fixing Kc to kcOf Pp with additional pointwise
transport hypotheses. The allowance argument does **not**
supply hKc_tr, hun or hus for that construction. No such
conversion is needed at line 287. Line 372 uses the other
gate type with the same block convention, requiring the separate
off-grid evidence if selected. Keep the declaration choices of
4.7.5.4 and avoid both duplicate aggregate declarations.
This is a paper specialization and supplies no measured build claim.
