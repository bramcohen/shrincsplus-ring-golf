# Shared execution of the token and count routines

| ID | Scope | Stage | Owner | Risk | Evidence | μG | Δ B | Δ CPU s |
|---|---|---|---|---|---|---:|---:|---:|
| W22.BT | 7.10.1.7 after 7.10.1.12 | 2 estimate, 3 argument | astra-w22 | med | SignTopTokens and SignCounts2752 specializations below | 0 | −2500 | 0 |

Use the placement argument from NonceBootCopy2752 at e7f88ca9c
on two other module pairs. Each declaration below goes inside the
original namespace and file with its original private code constants.
Keep both caller interfaces and all independent placement checks.

## Signer.TopTokens

```lean
theorem runAt {im : Image}
    (body : CodeAt im 0x107c (startCode ++ nextCode ++ endCode))
    (divideSite : CodeAt im 0x151c Startup.CODE_divmod_128_64)
    {s : MachineState}
    (pc : s.pc = 0x107c) (state : s.getReg .x2 = 0x18d0)
    (heap : s.getReg .x3 = 0x50000) :
    ∃ t k c, k ≤ 1324 ∧ c ≤ 1342 ∧ Steps im s k c t ∧ Exit s t (pair s)
```

Use the existing divide proof with divideSite in
Startup.divmod128_64_spec, keeping the same inputs, arithmetic,
register and frame conclusions. It costs at most 648 steps and
654 cycles. Apply symRun_sound using CodeAt.sub on body at
offsets 0, 9 and 23 for lengths 9, 14 and 5 respectively.
Between the three runs use the generalized divide twice. The
bounds are 9 + 648 + 14 + 648 + 5 = 1324 and
9 + 654 + 17 + 654 + 8 = 1342. The five register preservations
compose in reverse order on reads. Outside the designated stores
both divide calls leave memory fixed and stores_right and stores_left
eliminate the remaining updates. At those stores the same two
token and two quotient equalities supply the Stored fields. This
proves the existing Exit at the original pair with a common im.

Use body_at and divide_at in SignTopTokens, body_at and divide_at_log
in SignLogBootTokens2752. The private startCode, nextCode and endCode
lists agree word for word in pairs of lengths 9, 14 and 5. Compare
hex literals up to the first closing bracket in each definition.
If cross-module access to a private definition blocks conversion,
expose the three shared code definitions in Signer.TopTokens and
refer to them explicitly in the second body_at. Avoid any equality
claim about the two images as a whole.

## Signer.Counts

```lean
theorem runAt {im : Image}
    (a₁ : CodeAt im 4332 first) (a₂ : CodeAt im 4352 second)
    (dp : CodeAt im 5216 CODE_build_dp0_only) {s : MachineState}
    (pc : s.pc = 4332)
    (empty : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 →
      s.getMem a = 0) :
    ∃ t k c, k ≤ 36154 ∧ c ≤ 36154 ∧ Steps im s k c t ∧ Done s t
```

Use a₁ and a₂ in the two symRun_sound calls yielding Args. Use dp
in dpI_run, rows_run and Steps.of_ret inside the generalized build.
The initialization from empty memory and the Built projection do
not consume placement. Apply build at 0x10000 for width 43 and
limit 397. The first frame preserves the entire second half-open
interval [0x28000,0x40000), so the second build at 0x28000 for
width 54 and limit 435 has the required empty input. Its frame
preserves the first table and the 42 padding entries at 147632+8i
for i < 42 from row 10 and column 22+i. The largest address
147960 is below 0x28000. Compose the frames and registers as in
the original run. The two rowsCost bounds including their respective
12-unit overheads sum to 16517 + 19637 = 36154 for each counter.

Instantiate with first_at, second_at and counts_at of each module
separately. The private first and second lists match on all five
words each by the same literal comparison. Use shared exposed
definitions if necessary, retaining independent site proofs.

## Price

On the four-root manifest after the 58 bypasses, use the span
and compact count of NonceBootCopy2752, ending before the final
end line. SignLogBootTokens2752 from private theorem rejoin gives
6561 raw B and 3114 compact B. SignLogBootCounts2752 from private
structure Args gives 6331 and 2805 B. Reserve 3419 of 5919 compact
B for parameterization, specialization, visibility changes and axiom
reports. Charge neither launches nor checking savings. These spans
are disjoint from the copy proof. Validate the two image-specific
instances of each routine, all diagnostics and the full kernel replay.
No source edit is assumed in the present branch.
