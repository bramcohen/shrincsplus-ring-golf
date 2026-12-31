# W19.60 One exact ceiling per residue for HeaderTickets

In Alias29.Header.Price at 315d20a4c rename the direct definition of
powUp to powSlow and retain its formula. Write r = i % 256, q = i / 256,
N = hi^r·R and D = R^r with R = 2^40. The direct answer is
ceil(N·2^q / D). Generate one natural bank of 256 fields of width 73
and check the following single finite statement by kernel reduction.

    def entry (r : ℕ) := (bank >>> (73*r)) % 2^73

    theorem entries : ∀ r : Fin 256,
        entry r.val = divUp (hi^r.val * R * 2^32) (R^r.val)

Generate the bank from these right sides with eval% or a command.
The checked statement includes extraction so no unchecked width
assumption is needed. The replacement interface is

    def powUp (i : ℕ) :=
      if i / 256 ≤ 32 then divUp (entry (i % 256)) (2^(32-i/256))
      else powSlow i

    theorem powUp_eq (i : ℕ) : powUp i = powSlow i

Rewrite by powUp_eq at the start of grid_upper in Alias29HeaderExp.
Leave expU and the price checks evaluating the fast definition.

## Proof

For naturals x,y,t with y positive, divUp x y ≤ t iff x ≤ t·y.
Indeed the quotient of x+y−1 by y is below t+1 iff x+y−1 is
strictly below (t+1)·y. Positivity of y makes subtraction exact.
In the fast branch let M = 2^(32−q). For every t,

    divUp (entry r) M ≤ t
      ↔ entry r ≤ t·M
      ↔ N·2^32 ≤ (t·M)·D
      ↔ N·2^q ≤ t·D
      ↔ powSlow i ≤ t.

The second step uses entries at the remainder, the third uses
2^32 = 2^q·M and cancellation of M > 0. Take t equal to each
answer in turn and use antisymmetry. Outside this branch equality
is reflexive. In particular this argument handles exact multiples,
including r = 0, without rounding a rounded value in the wrong
direction.

Run python3 -I -B docs/reduction/scripts/ReaderHeaderPowers2752.py.
Every one of the 8448 fast indices agrees with the direct formula.
The 18688-bit bank has SHA256 of its lowercase Python hex representation
4bf6c4d47b0cb36b4338b2622cde5ae5b8088a1ebf8908aa4430526f27e7fa30.
The W19.59 pilot counted 30870 logical calls across the 63 central
tickets, 2186 distinct indices and maximum 7666. These are formula
counts, not kernel timings. Only the 256 table checks need the large
powers in the fast range. Generation may evaluate them separately.
Reserve +6500 B for generation and proofs, 0 μG and no CPU credit
pending measurement. Compare the finite bridge, ticket decisions,
peak memory and printed axioms together. Compatible with W19.59.
