# Invert a complete carrier transition before summing

Work in the Rolling namespace of Uniform2754HighSourceRollingRecurrence.
Keep the ordered census. For fixed block, source p and destination z,
at most one pair of pooled indices can have a nonzero contribution.
The terminal case moves the residual b into a different field.

```lean
def recoverJ (e : Bool) (w : Block) (p z : Census) : ℕ :=
  p.b - (if e then z.b - (w.marks-w.early+p.a) else z.c)

def recoverL (p z : Census) : ℕ := p.c+p.d-z.d

theorem lane_single (e : Bool) (w : Block) (p z : Census) :
    lane e w p z =
      reuse p.b p.c p.d (recoverJ e w p z) (recoverL p z) *
      advance e w p z (recoverJ e w p z) (recoverL p z)

theorem phi_single (c d l : ℕ) :
    phi c d l = ∑ r ∈ range (c+1),
      if r ≤ l ∧ l-r ≤ d then
        (c.choose r : ℚ) * d.choose (l-r) * (1/3 : ℚ)^(l-r) else 0
```

The recovered indices always belong to their ranges by truncated
subtraction. If advance has a true guard, substitute changed for z.
Admissibility gives j ≤ p.b and l ≤ p.c+p.d. The last coordinate
gives recoverL = l. For a regular block the c field is p.b−j. For
the terminal block subtract w.marks−w.early+p.a from the b field to
get p.b−j. In either case recoverJ = j. Apply sum_eq_single twice.
Every off-index term has false guard so its product is zero. Keep
the guard even at the recovered indices, since an impossible target
can still yield in-range candidates.

For phi, fix r. The inner test r+s=l forces r ≤ l and s=l−r. If
l−r exceeds d or r exceeds l, the entire sum is zero. Otherwise
use sum_eq_single at l−r. This leaves one sum of length c+1 and
one guarded advance instead of (b+1)(c+d+1) candidates with nested
coefficient sums. Substitute in entry by List.map_congr_left and in
roll by sum_congr. Every coefficient is equal, so both the final date
and the physical comparison keep the same charge. No deletion of a
physical theorem or byte saving is assumed from fewer operations.
