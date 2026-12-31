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
