# Reusing terminal prices at load six

For the width-16 row of the [Walk bill](Uniform2754WorkerThreeWalkBill2752.md),
the selector has parameters $(k,E,L,i,f)$. Put $c=k+E+L$ and $b=6-c$.
Only $c\le4$ remains after the minimum-degree-two test. The [cold digit
test](RetainColdClip2752.md) further restricts the two remaining exponents to
$u+j\le b-x$. These restrictions give a finite list of requests for
the tariff in the [replay](scripts/RetainColdJoin62752.py).

## Reuse

The [input generator](scripts/RetainCards62752.py) keeps the original
mask $m$, including the bits below $d$. Group requests by $(d,m,r,b)$.
Let $M$ be the first nonzero degree of the small front panel. To omit
all requests of degree below $M$, check both front panels for every
$0\le i\le a<M$. In the menu an overlap term of degree $D$ has front
degree $a\le D$. Hence both panels vanish throughout every omitted
request, and the rounded price is zero by `Low.price_zero`.

For the other requests, the extra count in the menu is at most $c-s$.
For each extra count $A$ and overlap index $R$ the rear degree is
$e=D-a+A+R$. Since $R\le a$ and $D\le b$, one has $A\le e\le6$.
The rank inputs at $(s,p,y)$ need only $0\le j\le s+p$, with all
sixteen mask slots. The row indices within each short list are therefore

* $a(a+1)/2+i$ for a front value,
* $e(e+1)/2+i-A(A+1)/2$ for a rear value,
* the mask slot for a rank value.

`PriceCache.Cards` allows any branching rule for selecting the list.
Each value carries its full key. If the position is absent or the key
differs, the lookup evaluates the original function. The equality
`Cards.cached_eq` consequently needs only validity of each list.
Likewise, `ColdClip.Rates.panel` checks the panel key before using the
degree bound or a stored price. This keeps the coverage counts below
out of the logical assumptions.

## Python counts

The exact generator gives the following counts before and after the
panel test. A panel is active if any request reaches the first
nonzero degree.

| $c$ | Groups with nonempty selector | Panels | Active panels | Prices to check |
|---:|---:|---:|---:|---:|
| 0 | 19 | 1 | 1 | 5 |
| 1 | 49 | 15 | 15 | 502 |
| 2 | 97 | 29 | 27 | 406 |
| 3 | 151 | 41 | 30 | 284 |
| 4 | 164 | 55 | 22 | 80 |
| Total | 480 | 141 | 95 | 1277 |

The 480 groups are among 885 reachable tuples $(k,E,L,i,f,x,t_x)$.
Three more groups vanish after pricing, leaving 477 nonempty profiles.
At $c=0$ the only nonempty selector has one entry of mass 184960.
The five prices and the degree-five cutoff supply all nineteen
reachable profiles for this selector.

Running `python3 -I -B docs/reduction/scripts/RetainCards62752.py`
lists the modules for the remaining input slices. Passing one of the
listed names as its sole argument emits that module.
