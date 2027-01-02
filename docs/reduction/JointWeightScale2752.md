# Exact quotients for the two arrival prices (6.2.2.13)

Let A=K.arrivals, U=K.u, R=K.order, D=K.den and B=K.b. Assume
D = 2*B*R*U^A and every m from 1 to A divides R. For the schedule
A=14, B=2048, U=32, R=360360 and D=1742594033425311077588470333440.
Both arithmetic assumptions hold by evaluating the 14 cases.

For i < A, p a site numerator, P the maximum numerator, put

    C = fall P c U 0 i * (D/U^i)
    F = (p ∸ c*U) * (fall P c U 1 i * (R/(i+1)) * U^(A-(i+1))).

The following natural identities hold exactly.

    C * U^i = fall P c U 0 i * D
    F * (2*B*(i+1)*U^(i+1)) = (p ∸ c*U) * fall P c U 1 i * D

The first division is exact since U^i divides U^A. For the
second commute the (i+1) factor against R/(i+1) and apply the
divisibility hypothesis. The two powers of U combine by addition
of exponents to U^A. These are precisely the factors used by
forcedRow and freeRow. Hence, with positive parameters, division
by D gives the product of i net prices for the compulsory case
or the first net price times the remaining i net prices divided
by 2*B*(i+1) for the free case. Zero site numerators and truncated
deductions require no separate cancellation.
