# The player residual at 2,752 bytes

## 1. Statement

Use the joint experiment of [Reader top §§1–3](ReaderTop2752.md)
with a fixed adversary and budget in the reader range. This R is the
disjunction inside the player sum, distinct from the uniform reader
witness of [End to end](EndToEnd2752.md). Put f = 2⁻¹²⁸, N = Q−6,
C = 119808, B = 26 C and ε = Pr[unusable]. Denote the launch event
by I, exceptional linked orders by L, serviced middle hit count by M
and all asks at the reserved address by D⋆. These vanish off usability.
With the guarded instantiation below, on the full sample space,

    1_R ≤ 1_I + 1_L,
    E 1_R ≤ f E D⋆ + C f E M + 2⁻¹⁵⁰⁰ + B·2⁴⁰ f ε + 6 N f².

Equivalently on an equiprobable expansion of size W multiply the
second line by W and replace each expectation by its sum divided
by W. Use the original weights for a general finite law. There is
no division by the mass of retained samples. The first line does
not hold for arbitrary residual predicates. In particular a raw
failure of upper identification on a path already paying a mark
must not enter R again.
