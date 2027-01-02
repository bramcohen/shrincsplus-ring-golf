# Unrestricted exit count at each tail cell (6.2.2.13)

Let M.force ≤ 4 and f = forced M. Set p0 to [1] for f=0
and to step [1] (16−2·2^(M.force−1)) (2·2^(M.force−1))
otherwise. Define

    v = repeated (xRun M.support 4) (zRun M.support 4) m
          (repeated 15 1 c p0)
    X = (List.finRange (radix b)).flatMap fun a =>
          block M (rankToken b a) 1 c m.

Then, with n = radix b,

    mass (counts h X) 0 0 = n^(c+m+f+1) * v.getD h 0.

For any B, fixed target a, the singleton factor evaluates to 1.
Each entering token evaluates to (15+B)n by evToken at zero.
Each extra evaluates to (Xrun+Zrun·B)n by runs. The forced power
is one when f=0, and otherwise evaluates by evToken using
2^M.force = 2·2^(M.force−1). This equals n^f * poly B p0.
Apply crossEval, copiesEval, repeatedValue and the laws of powers
to get n^(c+m+f) * poly B v. The result is independent of a.
Add over the target list and apply polyRead to extract h.
The result counts both response classes together with no rank
or bit normalization yet. Exits outside the list read zero.
