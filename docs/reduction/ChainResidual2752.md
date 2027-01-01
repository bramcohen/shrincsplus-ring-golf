# The remaining small Chain transitions

Use Uniform2754BlockFoldGeneric. Scalar and Bins need different
hypotheses. Bins handles signed coefficients. Scalar's order bound
uses positivity. Prefix has a physical age lemma already.

## Scalar

In Uniform2754.ChainScalarProof after Uniform2754ChainScalarProofWindow,
with Finset open, retain the previous pre-thinning count n. After
drawing j more from k live, the next bound is k+j rather than n+j.

```lean
def cappedRun (R : Rates) (f : ℕ → ℚ) : ℕ → ℕ → ℕ → ℚ
  | 0, _, k => f k
  | d+1, n, k => ∑ j ∈ range (11-n), run R (cappedRun R f d (k+j)) k j
def tower (G : Kernel) (f : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0 => f
  | d+1 => next G (tower G f d)

theorem cap_transfer {R : Rates} {G : Kernel} (a : Upper R) (q : Quoted R G)
    (f : ℕ → ℚ) (nn : ∀ i, 0 ≤ f i) (d : ℕ) :
    (∀ i, 0 ≤ tower G f d i) ∧
    ∀ n k, k ≤ n → cappedRun R f d n k ≤ tower G f d k

theorem two_steps (R : Rates) :
    window R = ∑ k ∈ range 11, eg x k * cappedRun R guard 2 k k
```

Induct on d. At zero use nn and equality. At successor apply nextNN
to the first conjunct, then transfer a q k n hk with f indexed by j
equal to cappedRun R f d (k+j) and g equal to tower G f d. The
continuation proof is the second conjunct at k+j and i ≤ k+j.
Two expansions give two_steps by function eta. Apply cap_transfer
with guardNN and sum against egNN to recover window_le at exactly
the same price. The two applications of next are foldVal on two
copies of G. The overflow and Matches obligations remain unchanged.

## Bins

In ChainBins.Spill after Uniform2754ChainBinsConvolve use

```lean
def binRow (p : ℚ × ℚ) (f : ℕ → ℚ) (i : ℕ) := p.1*f i+p.2*f (i+1)
theorem bins_fold (a b c d : ℚ) (k m : ℕ) (f : ℕ → ℚ) :
    mix a b c d k m f = _root_.Uniform2754.BlockFold.foldVal binRow
      (List.replicate m (c,d) ++ List.replicate k (a,b)) f
theorem bins_swap (a b c d : ℚ) (k m : ℕ) (f : ℕ → ℚ) :
    mix a b c d k m f = mix c d a b m k f
```

Induct on the list for the append law of foldVal. A replicated
singleton row folds to conv by induction, appending the last copy
at the right so conv's successor equation applies. This proves
bins_fold. To swap, induct on m and use addSecond on the left and
conv on the right with function extensionality. Thus counts in the
same file gives a physical census followed by either block order
at 0 additional μG. No maximum over these signed rows is warranted.

## Prefix

In Paired.Forest.Single.Prefix.Mixed after Uniform2754ChainPrefixProofShift

```lean
theorem prefix_full (w : Window) (n a i t : ℕ) :
    move w n a i t = Paired.Duty.fullStep w n a i t
```

Both constructors retain min y (n−x−a) in the last cohort and
clear its tag exactly at zero. The proof is rfl. Rewriting
shiftWindow at this equality carries Tracks through the Terminal
register. Retain the actual engaged, stays and codeOf quantities.
This shares the transition and leaves the prices separate.
