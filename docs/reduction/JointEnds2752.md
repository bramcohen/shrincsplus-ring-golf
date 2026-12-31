# Removing the terminal and mixing shape checks

In InteriorFold.Bands.Dated, open Boundary and Uniform2752InteriorBandValue.
Use the same inputs as JointDated2752. For any guard price G and compressed
terminal count h, take the maximum of the necessary ceilings in the fiber
of h. This computes the least possible nonnegative integer first component
of each used terminal entry.

```lean
def digit (G : ℕ → ℚ) (h : ℕ) : ℕ :=
  ((Finset.range 13).filter (fun c => index 11 c = h)).sup fun c =>
    ⌈G c * 2^200 / scale 11 c⌉₊

def terminalVec (G : ℕ → ℚ) : Vec :=
  (List.range 5).map (fun h => (digit G h, 0))

theorem terminalOk (G : ℕ → ℚ) : Terminal (terminalVec G) G

theorem leastDigit {v : Vec} {G : ℕ → ℚ} (ok : Terminal v G) (h : ℕ) :
    (digit G h : ℚ) ≤ (qat (qvec v) h).1

def before (b : ℕ) : ℕ := if b = 0 then 28 else if b = 1 then 18 else 12

def Rows (c : Case) (a : Data) (tab : ℕ → List (List ℕ)) : Prop :=
  ∀ x ∈ a.flags (c.2.2/4), x.mix = tab x.f ∧
    ∃ rows F cap, Uniform2752InteriorBandFirstTerms.firstTerms rows F cap
      (centers (c.2.2/4)) (before (c.2.2/4)) = some x.mix

def quote (tab : ℕ → List (List ℕ)) (f n d : ℕ) : ℚ :=
  (((tab f).getD n []).getD d 0 : ℕ) / (2^231 : ℚ)

theorem mixPaid (k : Fin 3) (q : ℕ) (c : Case) (a : Data)
    {tab : ℕ → List (List ℕ)} (h : Rows c a tab) :
    MixFit (inputs k q c a).front (inputs k q c a).blocks (quote tab)

theorem ends (k : Fin 3) (q : ℕ) (c : Case) (a : Data)
    {tab : ℕ → List (List ℕ)} (h : Rows c a tab) (G : ℕ → ℕ → ℚ)
    (t0 : a.T0 = terminalVec (G 0)) (t4 : a.T4 = terminalVec (G 4)) :
    Ends (16*2^k.val) q (inputs k q c a) G
```

The guard proof divides by positive scale. For every c ≤ 12 the
ceiling at c is bounded by the supremum at its index. The index is
at most four. Reading the mapped range gives this exact first entry
and marked component zero. Conversely a Terminal proof bounds
every ceiling in the fiber by its existing natural first component,
so the supremum cannot exceed that component. This includes h
outside the vector, where the empty supremum is zero. The calculation
agrees with rounding before dividing by 16^j because for positive
integer m and integer n ≥ 0, ceil(x)/m ≤ n iff x ≤ mn.

For the first-date mix, the actual entering limits from sizes in
Uniform2754WorkerThreeEarlyBlocks.py are 33,18,12 before truncation to
28. At b=0 the compression threshold is 29 and the last required row is
28. At b=1 it is 7, and later it is 4. Apply first_lookup at
min 28 (centers b) to read exactly that last row. It exists even if
the underlying rows have varying lengths. This gives width b entries.

The reversed list at position i < 11 has physical date 10−i.
The first bit identifies the date with c.2.2/4. Matrix translation
preserves flags and their mixing tables. At that date the indexed
table in Rows supplies their common value for each flag, so MixFit
is equality even beyond a row's length, using the same defaults.
Combine the length and row facts with initial from JointDated2752
and the terminal result. Use G = guardRate rate for the source.
The numerical guard counts, sieve row construction and entry fees
remain separate.
