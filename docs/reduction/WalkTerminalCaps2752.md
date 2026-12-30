# W3 — revised terminal comparison and its consumer

Use the conditional Receipt proof in [WalkReceiptCorrection](WalkReceiptCorrection2752.md).
Replace the entire terminalTicks vector in [RetainJointPort](RetainJointPort2752.md)
by the following values in order q=1 through 28. Each line continues
the preceding line.

    0, 0, 350957700, 54626071, 976935797
    232227, 1669011, 8457573, 32801069, 100881834
    261930711, 599609187, 1180259272, 2120821305, 3289089174
    4577893349, 5852787877, 7267472315, 8447677838, 9528364834
    10463003856, 10651948286, 9743584494, 9469675767, 9009925081
    6951793860, 7952519536, 5952299369

For each of the last 23 entries the integer test is
t[q−1] = U(q,16)+U(q,32)+U(q,64)+18 with U from
[WalkBill §1](Uniform2754WorkerThreeWalkBill2752.md). This is three
separate allowances of six for rounding the stage receipts.
Use this same vector to define both tCap and the target in WalkRows.
The unrevised vector is unsuitable already at load 6, where 191612
is below the refined width-16 quote of 218599.

Start from Radius.measuredBound. At q≤2 simplify forwardRate to
zero. At q=3,4,5 apply paidThree, paidFourOnce, paidFive respectively
against the first three nonzero caps by rational comparison.
For q≥6 use joinedBound followed by the corrected WalkRows
inequality at t=q−1. Sum these inequalities over Fin 28, pulling
out the common divisor. The integer sum of the first five entries
is 1382519568. The rest sum to 113464697411+23·18. Hence

    dutyPrice (Radius.naturalDeck gridUnit)
       ≤ 114847217393 / 10^9
       ≤ 117578906 / 10^6.

The second comparison clears to a nonnegative difference of
2731688607. This is the requested W3 leaf given W1, with no
additional price beyond the W1 correction.

**Consumer correction.** The old retainOfRows last comparison
does not follow from the revised cap. Even granting its own
918.182972 direct quote, addition gives 1033.030189393 before
the shared 0.123 fee, exceeding 1023.28 by 9.750189393.
[retain_natural](../../src/Uniform2752LocalFourM1.lean) is
parameterized. To preserve that old conclusion by this addition
would require D ≤ 908.432782607. For the grouped allocation of
[RetainStructure](RetainStructure2752.md) use its separate direct
input D ≤ 1016.573717. This gives 1131.420934393 ≤ 1134.152623
before the same single fee. This arithmetic supplies no direct
input and makes no claim that the old target is itself false.
