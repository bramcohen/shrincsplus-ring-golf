# A shared row window for coefficient extraction

On de28e19f0, the inner sum of stepWith reads coefficients of a
single natural v, packed with stride 29 in base 2^720. For fixed
c, each requested a satisfies a ≤ 6, since the length is at most
min (6-c) m + 1 or one. A seven-digit window is therefore enough.
Keep a fallback so the equation is unconditional, even on malformed
inputs. Work in Alias29.Integer.Recover.

```lean
def rowWindow (v c : Nat) :=
  (v >>> (720*(29*c))) &&& (2^5040-1)

def windowCoef (v a c : Nat) :=
  if a < 7 then (rowWindow v c >>> (720*a)) &&& (2^720-1)
  else coef v a c

theorem windowCoef_eq : windowCoef = coef
```

Apply function extensionality and split at seven. For a < 7
put r = 720*a, h = 720*(29*c), m = 5040-r and w = v / 2^h.
Both masks are reductions modulo powers of two. Since m ≥ 720,
2^720 divides 2^m. The subword identity used in Alias29Chunk
now gives

    ((w % 2^5040) / 2^r) % 2^720
      = ((w / 2^r) % 2^m) % 2^720
      = (w / 2^r) % 2^720
      = (v / 2^(720*(a+29*c))) % 2^720.

The first equality factors 2^5040 as 2^r times 2^m. The second
uses divisibility and the last uses nested division. The fallback
is definitional. No claim about carries in v is needed.

For a variant replace coef only in stepWith, then rewrite
windowCoef_eq in the unfolded stepWith term after substituting
the residual equation. To avoid unfolding under the continuations
instead parameterize stepWith and atWith by a coefficient function,
instantiate windowCoef in accelerated and use the equation before
the final reflexivity step. Existing statements stay unchanged.

## Size of the intermediate shifts

At each of five dates split the 4961 keys at midpoints to depth
four. Within a block count each (n,y,z,ty,tz,c,a) once, using
n = q-k-x-y-z and the exact stepWith bounds on c and a. Group
by dropping a for the row count. Estimate the width of each
direct shift in base-2^720 digits by 29*(n+y+z-c)+1-a. Charge
the window version 29*(n+y+z-c)+1 per row and 7-a per slot.
These are width proxies, assuming sharing within a block and no
sharing across blocks. They omit the cost of masks and control.

| Group | Slots | Rows | Direct width | Window width |
|---|---:|---:|---:|---:|
| T07 | 1123935 | 281040 | 440161360 | 108087995 |
| T12 | 449680 | 112420 | 166960360 | 40953150 |

Multiplying each load's fractional width cut by its clipped TR7
stage 4 through 8 CPU gives 6615.55 s and 2588.78 s times the
fraction of work attributable to these shifts. At one percent
this is 66.16 s and 25.89 s gross. Extra shift and lookup overhead
may erase the savings. Do not add this proxy to earlier estimates.
The comparison requires paired probes against de28e19f0.
