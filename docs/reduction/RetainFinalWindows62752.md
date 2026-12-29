# Terminal subtotals at width 16 and load six

The [terminal replay](scripts/RetainFinalWindows62752.py) reads the exact
mass literals in `RetainSixthBand062752` through `RetainSixthBand662752`
and `RetainSeventh62752`. There are 4,168 propagated states and 687 direct
states. The two values are combined before any division.

For each state the [profile](RetainColdClip2752.md) supplies a list of
cold coefficients indexed by the representative direction and two
exponents. Dot the list against the corresponding cold digits. For
the incoming digit indexed by $(E,L)$ the weight on this dot product
is that digit times $4096^{6-E-L}23120^{6-k-E-L}$. The degree cutoff
discards $k+E+L>4$. Multiplication by the state mass and summation in
the original order gives the integer subtotal.

Let $U_b$ denote the Python replay's `deck(16,b,6)`, and let $S$
and $J$ be the propagated and direct subtotals. The score is
$N=S+(U_1/U_7)J$. The quotient $F=U_1/U_7$ is integral. Write $D$
for `widthDen`, $A$ for `widthAtom 0`, and $P$ for `Load.pooled 0 6`.
The [window generator](scripts/RetainFinalRows62752.py) checks the
same integer inequality as `exactTarget 5 0`:

$$
N\le F\left\lfloor\frac{218599 D\,2^{192} U_7}{10^9 A P}\right\rfloor.
$$

The unrounded Python cost is approximately 218598.976299 ticks.
The floor in this bound is applied before multiplying by $F$.
Rounding the separate subtotals can spend more than the available
margin.

For a list $X$, `window f X a n` takes $n$ terms after dropping $a$.
The proof `window_step` adds the resulting exact subtotal to the value
of the suffix beginning at $a+n$. The last window uses the length
of $X$ to show that the suffix is empty. This argument allows any
partition into consecutive nonoverlapping windows.

Run `python3 -I -B docs/reduction/scripts/RetainFinalRows62752.py 32 5`
to list the modules for windows of 32 states, at most five per module.
A third argument selects a module to emit. The final module name is
`RetainScore1662752`. The generator checks the integer bound before
emitting that module.
