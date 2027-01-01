# Unconditional tail divisibility on the four book shapes (6.2.2.13)

    theorem exactTail (K : Consts) (T : TailIn)
        (mass : K.mass = 2^416 * fact 14) (ratio : K.ratio = 16)
        (b : K.b = 2048) (u : K.u = 32)
        (shape : 28 ≤ T.k ∨ (T.before ≤ 18 ∧ 7 ≤ T.k) ∨
          (T.before ≤ 12 ∧ 4 ≤ T.k)) : tailExact K T = true

Write f for the indicator of a forced day. The outer range implies
c ≤ 28 and c ≤ T.before, the inner range implies m+f ≤ 14
even for empty support. The divisor is

    2^(4*(c+m+f) + 4*(c∸T.k) + 17*m) * fact m.

The three alternatives give exponent at most 406, 410, 374
respectively. Thus the power divides 2^416 and fact m divides
fact 14 by induction on the larger index. Multiply divisibilities.
This even covers the core indices skipped by the Boolean test.
It proves independent of site values that multiplying the computed
integer scale back by its divisor returns K.mass.
