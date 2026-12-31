# Three-bit shift certificates for Interior prefixes

Use History over 53240aec6. The next flag is always one of two
children. Pack eight flag groups at each level, with unused rows
and source values zero. Use a relation that compares only flags
below the reachable limit at that level, leaving unused rows
unconstrained. Zero padding does not change the cost when those
columns are unused. The following test also works without padding
when all eight flags are present.

```lean
def child8 (f : Fin 8) (b : Bool) : Fin 8 :=
  ⟨(2*f.val+b.toNat)%8, by omega⟩

def below8 (f g : Fin 8) : Prop := f.val &&& g.val = f.val

def flip8 (f g h : Fin 8) : Fin 8 :=
  ⟨(h.val ^^^ ((child8 f false).val ^^^ (child8 g false).val)) % 8, by omega⟩

theorem flip8_spec : ∀ f g h : Fin 8,
    flip8 f g (flip8 f g h) = h ∧
    ∀ b : Bool, flip8 f g (child8 f b) = child8 g b

theorem child8_order : ∀ f g : Fin 8, below8 f g →
    ∀ b : Bool, below8 (child8 f b) (child8 g b)

theorem child8_pair : ∀ f : Fin 8, below8 (child8 f false) (child8 f true)
```

Check the three finite statements by kernel decision, unfolding
below8 before deciding where needed. The two children of f have
the same two high bits and opposite low bits. XOR of the two
even children therefore changes exactly the high bits needed by
either child, and applying it twice cancels.

```lean
theorem two_children {m n : ℕ} {K : Type} (pack : Fin n ≃ Fin 8 × K)
    (flag : Fin m → Fin 8) (P : Fin m → Fin m → Prop)
    (R : Fin n → Fin n → Prop) (M : Fin m → Fin n → ℕ)
    (support : ∀ i t, M i t ≠ 0 → ∃ b, (pack t).1 = child8 (flag i) b)
    (check : ∀ i j, P i j → ∀ b z,
      let x := pack.symm (child8 (flag i) b,z)
      let y := pack.symm (child8 (flag j) b,z)
      M i x ≤ M j y ∧ R x y) :
    ShiftRows P R M
```

Fix i,j related by P. On Fin n use the permutation sending t to
pack.symm (flip8 (flag i) (flag j) (pack t).1,(pack t).2).
It is its own inverse by flip8_spec and pack.apply_symm_apply.
At a zero coefficient use Nat.zero_le and contradiction. Otherwise
obtain b from support. Evaluate check at b and (pack t).2. Its
first index equals t by the support equality and pack.symm_apply_apply.
Its second equals the image of t by the same equality and flip8_spec.
This proves both obligations of ShiftRows.

In the intended application K records destination count and mark.
The check of R follows from child8_order and successor reachability,
since a flag below 2^b shifts to one below 2^(b+1), with reduction
modulo eight at saturation. Use child8_pair to apply linear_upper.
The row comparisons must still be checked at the same child bit,
count and mark. Comparing totals alone does not suffice.

## Finite check on the selected matrices

Run `python3 -I -B docs/reduction/scripts/InteriorShiftRows2752.py`
from the repository root. For each group take a case of maximal
first date, so its plain prefix spans the whole shared range. The
equality of the plain matrices across cases of that group was
checked separately in InteriorPool2752. In a prefix block b the
relative day is 4 and the late switch is false. Block zero has
29 input rows per flag, with no extra row for count 29. Block one
has eight including the overflow row, and later blocks five.

The check adds the four terms of linearEntry by successor flag,
destination count and mark, combining coincident keys. For each
reachable flag f and every reachable g containing f, it checks the
shift permutation on each positive coefficient, verifies reachability
and bit inclusion at the successor, and compares against the
coefficient at g with zero as the default. Counts include reflexive
comparisons. The digest is over the flattened rows in plan order.
This verifies integer comparisons in the proposed evaluator only.

For 631 groups and 2,472 prefix applications the check visits
144,692 component rows, with 1,185,387 nonzero coefficients.
All 361,724 row comparisons and 3,291,445 coefficient comparisons
pass. Row digest
`979a35391d7f9365db0ec09d3e0516f940ca640294db29bafd82b43888424d2b`.
The two stdout lines have SHA256
`b99b736371dc6717baf0065c3f1f1ef14c6b0054de2452883690da0481816ce7`.
