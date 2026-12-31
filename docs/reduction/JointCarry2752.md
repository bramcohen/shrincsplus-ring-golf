# Deterministic continuation on every ordinary live edge

In Joint.History write codeDay j d = j + (if d ≤ 6 then d else d-6).
Define nextCode j b d to be d when 4*(b+1) ≤ codeDay j d and zero otherwise.
The d=0 case always gives zero. If Dated.Slot c t d then codeDay c.2.2 d = t.

```lean
theorem ordinaryCode (S : Source k q) (c : Case) (b : ℕ) (s x : State)
    (live : EdgeLive (supported S.family c) b s x) (ord : b ≠ c.2.2/4) :
    (addr (b+1) x).change = nextCode c.2.2 b (addr b s).change
```

Membership supplies a descriptor with matching date, and trace_vertex
reads the entering change. Before the first block both codes are zero.
After it, split on compulsoryArr. The compulsory branch carries
6+(t-j) exactly through block t/4 for j < t ≤ j+6. The free branch carries
nearCase in [1,6] through block (j+nearCase)/4. For both, survival to
b+1 is the displayed test. Neither can restart once expired. At block
11 use terminal_good to exclude the fallback address. The same proof
gives zero entering change at the first block.

For p = Dated.inputs k q c a, b < 11, fi in the dated matrix block and
src : ChangeSource (p.stateAt (b+1)).1 (p.stateAt (b+1)).2 fi d op W,
prove

```lean
p.flagsAt (b+1) (nextCode c.2.2 b d) = W
```

Plain has d=0. Local has day below 4*(b+1) by localKeys. Both read the
plain state. Old has day at least 4*(b+1) and nonzero code by stateCodes.
Induct down the distinct-key list to show carried returns the given W.
This proves the full flagsAt equality on ordinary supported edges.
At the first date the outgoing edge must match nextCode of the chosen
summand. That additional condition cannot be dropped because its entering
code alone is always zero.
