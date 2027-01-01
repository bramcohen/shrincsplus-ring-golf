# Constant-size mask expressions for the short-set interleave

At 165513edfb preserve the profile and the per-piece interleave theorem.
The six timeouts do not isolate a declaration. Remove a large recurring
normal form and bound the work per module independently. In the namespace
of SetReplay open Uniform2752InteriorBandSieveImagesFast and
Uniform2752InteriorBandSieveRef as well.

```lean
def lowMask (k : Nat) := (2^4096-1) / (2^(2^k)+1)

theorem lowMask_eq (k : Nat) (hk : k < 12) : lowMask k = maskOf k

def level : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => lvl (2^k) (lowMask k) (level k x)

theorem level_eq (k x : Nat) (hk : k ≤ 12) : level k x = swarUp k x

def quickImages (ivs : List (Nat × Nat)) : List Nat :=
  (List.range 5).map fun k => level 12
    (ivs.foldl (fun z iv => z ||| block iv.1 iv.2 (k+2)) 0 % 2^2050)

theorem quick_eq : quickImages = imagesFast

def quickProfile (A : List Arc) (p : List Nat) : Profile :=
  (p.length, gapA A 0 p, eta (firstAge1A A p) (lastAge1A A p),
    quickImages (intervalsA A 0 p))

theorem quickProfile_eq (A : List Arc) : quickProfile A = profileA A

theorem il0 : interleave (colOfA arcsL) (profileA arcsL) pc0 L0 = true
```

Put B = 2^(2^k) and n = 2^(11−k). The low halves in maskOf
are n copies of B−1 at radix B². Multiplication by B+1 turns
every digit into B²−1, giving B^(2n)−1 = 2^4096−1, since k < 12.
Thus the quotient is exact. Prove lowMask_eq once by interval_cases k
and decide +kernel on the twelve numerals with elevated maxRecDepth.
An alternative if packR is too slow even once is induction on n for
the multiplication identity, then twelve numeral checks of exponents.

Induct on k for level_eq. At zero both sides reduce to x. At k+1
rewrite level and swarUp once, lowMask_eq k by the given bound, and
the induction hypothesis at k. Function extensionality in ivs followed
by List.map_congr_left and level_eq 12 proves quick_eq. Rewriting under
the tuple proves quickProfile_eq. For each il use
`rw [← quickProfile_eq arcsL]` then `decide +kernel`. The proposal
may use quickProfile too. The full original profile equality remains
in the statement. Kernel sharing may already cache some masks, so
measure the pilot. This formula removes up to 2048 recursive packR
steps per mask without an extra table.

For independent scheduling partition each old (j,start,count) into
consecutive pieces of at most 500 rows. Keep each in its own module.
For offset d use drop (start+d), take min 500 (count−d), and the
same arguments to proposeColumns. The half-open intervals partition
the old one. In SetsIndex regenerate split0 through split23, pieces
and pieces_ok in the original order with these new pieces. Reuse
slOf_pieces with associativity. For each column filtering and mapping
commute with concatenation, hence each column remains in order with all
multiplicities. Columns.mem_pairs still uses interleave_sound separately
on each piece. No old queue needs to be appended in a kernel check.
Pilot a first and a late slice of chunk 5 before scaling up. If a late
slice alone times out, separate proposal evaluation from the check to
distinguish chunkA generation from profile evaluation.
