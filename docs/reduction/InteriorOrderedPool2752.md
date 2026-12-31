# Propagate ordered bounds without ordering the exact suffix

Work in History at 947aaf6a6. The matrix order check is local and
uses only integers. Let the relation compare flags by bit inclusion
at the same count and component. For a fixed pair of comparable
flags the two left successors differ by the same bits as the two
right successors, after shifting one place and truncating. XOR by
that difference permutes the next indices, keeping count and
component fixed. On the support of the smaller row it maps each
child to the corresponding larger child. Coefficient comparison
after this permutation therefore suffices. Requiring this comparison
of child flags even at zero coefficients would be too strong. For
example swapping flags 0 and 2 also sends 2 to 0.

```lean
def OrderedVec {n : ℕ} (R : Fin n → Fin n → Prop) (v : Fin n → ℚ) :=
  (∀ i, 0 ≤ v i) ∧ ∀ i j, R i j → v i ≤ v j

def ShiftRows {m n : ℕ} (P : Fin m → Fin m → Prop) (R : Fin n → Fin n → Prop)
    (M : Fin m → Fin n → ℕ) :=
  ∀ i j, P i j → ∃ e : Equiv.Perm (Fin n),
    ∀ t, M i t ≤ M j (e t) ∧ (M i t ≠ 0 → R t (e t))

theorem shifted_dot {m n : ℕ} {P : Fin m → Fin m → Prop} {R : Fin n → Fin n → Prop}
    {M : Fin m → Fin n → ℕ} (ok : ShiftRows P R M)
    {v : Fin n → ℚ} (hv : OrderedVec R v) :
    OrderedVec P (fun i => ∑ t, (M i t : ℚ) * v t)
```

Nonnegativity is termwise. For i,j related, reindex the right
sum by the given permutation. At a zero coefficient use its
counterpart's nonnegativity. Otherwise multiply the coefficient
and continuation inequalities using nonnegativity.

```lean
theorem ordered_pool {ι : Type} (s : Finset ι) (sz : ℕ → ℕ) (depth d : ℕ)
    (hd : 0 < d) (M : ∀ b, Fin (sz b) → Fin (sz (b+1)) → ℕ)
    (R : ∀ b, Fin (sz b) → Fin (sz b) → Prop)
    (Y : ι → ∀ b, Fin (sz b) → ℚ)
    (A : ι → ∀ b, Fin (sz b) → ℕ)
    (V : ∀ b, Fin (sz b) → ℕ)
    (ord : ∀ c ∈ s, ∀ b ≤ depth, ∀ i j, R b i j → A c b i ≤ A c b j)
    (shift : ∀ b < depth, ShiftRows (R b) (R (b+1)) (M b))
    (top : ∀ c ∈ s, ∀ i, Y c depth i ≤ A c depth i)
    (step : ∀ c ∈ s, ∀ b < depth, ∀ v, OrderedVec (R (b+1)) v →
      (∀ j, Y c (b+1) j ≤ v j) → ∀ i, (d : ℚ) * Y c b i ≤
      (d : ℚ) * A c b i + ∑ j, (M b i j : ℚ) * v j)
    (last : ∀ i, ∑ c ∈ s, A c depth i ≤ V depth i)
    (row : ∀ b < depth, ∀ i,
      d * (∑ c ∈ s, A c b i) + ∑ j, M b i j * V (b+1) j ≤ d * V b i) :
    ∀ i, ∑ c ∈ s, Y c 0 i ≤ (V 0 i : ℚ)
```

By decreasing induction on b ≤ depth construct a function
Z : ι → Fin (sz b) → ℚ. For each c in s it is ordered, nonnegative
and dominates Y c b. Additionally its sum at each i is ≤ V b i.
At depth take Z equal to A cast to rationals. Given next bounds W,
take Z c i equal to A c b i plus the M b i dot W c divided by d.
Apply shifted_dot and ord to get order. Apply step at W c to get
domination by positivity of d. To bound the sum multiply by d,
distribute, cancel the denominator, interchange sums and use the
upper bound on the W sums followed by row, exactly as in prefix_sum.
At zero sum the domination and conclude. This needs no order on Y.
Neither monotonicity of the aggregate V nor a stored table of Z is
required.

For a plain block instantiate step by InteriorLinearRow2752. Each
left child is related to the right one so the ordered v bounds both
at the right. At the first date use the rounded suffix as A and
the nonnegativity of the dot product. Later put both Y and A equal
to zero. These applications require the actual indexing and bounds
to be checked separately.
