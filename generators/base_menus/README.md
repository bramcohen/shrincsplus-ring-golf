# Fitted occupancy bases

Run `timeout 30 python3 -B generators/base_menus/generate.py OUT` with Python 3.10+
to generate `Uniform2754LightBaseMenus.lean`. It imports `Uniform2754T2Sources`
and defines `Sources.BaseMenus.base : Fin 28 → Fin 3 → Nat → Menu` in the
`ChainRim.Radius` namespace. The driver checks the SHA-256 manifest before
writing the module.

The input in `data/base_menus/slopes.txt` records the fitted slopes from
the original 330 parameter arrays for loads 7 through 28 and 45 new arrays
for loads 4 through 6. The latter use the same backward fitting method,
with a separate fit at each load. Each row starts
with load q, forward stage b and width index i. Stages 5 through 7 share a
row across widths (i = -1). At stages 1 through 4, i selects 16, 32 or 64.
The next 24 entries are the four multiplicative slopes for k, x, y and z in
each of the six groups, in order of 3 times the incoming bit plus min(k,2).

The fitting pass stored logarithms followed by 64 tag intercepts per group.
The input preserves each binary64 slope immediately after exponentiation
as an exact hexadecimal float. The generator multiplies by 2^24 and rounds
up with integer arithmetic. This avoids platform differences in exp near
an integer boundary. The reverse chain uses t = q-1 and m = 7-b. Lean
recomputes the tag intercepts from the continuation costs.

Loads one and two are unused. Load three uses the constant group menu.
These three loads and out-of-range fields return 2^24 (unit slope).
These are proposal values. The manifest checks reproduction, and the bill
row and room inequalities remain separate proof obligations.
