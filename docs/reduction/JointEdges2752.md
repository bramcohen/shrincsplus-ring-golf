# Edge support and flag labels for the eleven blocks

Use the source S and case c, and let L u mean supported S.family c u.
Write enter u i = vert u.1 u.2 i.castSucc. Put

```lean
def EdgeLive (L : Trace11 → Prop) (b : ℕ) (s x : State) : Prop :=
  ∃ t, L t ∧ ∃ i : Fin 11, i.val = b ∧ enter t i = s ∧ t.2 i = x
def labels (b : ℕ) : List ℕ :=
  if b ≤ 9 then List.range (2 ^ min 3 b) else [0,2,4,6]
def rightBit (x : State) := decide (x.2.1.val % 2 = 1)
theorem edgeFlags (S : Source k q) (c : Case) (b : ℕ) (s x : State)
    (live : EdgeLive (supported S.family c) b s x) :
    (addr b s).flag ∈ labels b ∧
    (addr (b+1) x).flag = (2*(addr b s).flag + (rightBit x).toNat)%8
```

For a supported trace take a member and substitute its trace.
The initial flag is zero. Each new bit is zero or one. At dates 1 and
2 this gives strict bounds 2 and 4. From 3 through 9 use Fin 8.
At date 10 use quiet_flag at 9 to get even parity. All label lists are
duplicate-free. The recurrence gives parity of the child flag even
after reduction modulo eight. At date 11 use terminal_good with the
source bounds to rule out address fallback. Earlier addresses are literal.

Restrict weights to EdgeLive by setting all other entries to zero.
Every active trace keeps its entire rowPrice product, hence any ScalarQuote.
Every active row with nonnegative weights inherits its scaled PhysicalDate
from lowerDate since the scaling divisor is positive. Conversely, given
a PhysicalStep whose weights vanish off EdgeLive, take side = rightBit.
Its flag link then follows automatically from edgeFlags and the address
of the source. Only the continuation equality, raw costs, stored operation
and nonnegativity remain. This last construction applies to the weights
of the step itself, including each first-date summand separately.
