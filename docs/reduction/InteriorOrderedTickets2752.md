# From ordered prefixes to the proposed Interior tickets

Use History over InteriorExactSource2752, InteriorOrderedPool2752 and
InteriorPrefixBill2752. Bind k : Fin 3, q : ℕ and S : Source k q.
Each case supplies a physical proof without any per-case rounded
evaluation. Only the marked component of the output enters the
initial sum. Let read select those components in the flattened
vector at flag zero.

```lean
structure OrderedBill (S : Source k q) (s : Finset Case) (n : ℕ) where
  sz : ℕ → ℕ
  depth : ℕ
  d : ℕ
  hd : 0 < d
  M : ∀ b, Fin (sz b) → Fin (sz (b+1)) → ℕ
  R : ∀ b, Fin (sz b) → Fin (sz b) → Prop
  Y : Case → ∀ b, Fin (sz b) → ℚ
  A : Case → ∀ b, Fin (sz b) → ℕ
  V : ∀ b, Fin (sz b) → ℕ
  init : List ℕ
  read : ℕ → Fin (sz 0)
  physical : ∀ c ∈ s, ∃ h : ExactSource S c, h.p.initial = init ∧
    ∀ i < init.length, (qat h.p.outputVec i).2 ≤ Y c 0 (read i)
  ord : ∀ c ∈ s, ∀ b ≤ depth, ∀ i j, R b i j → A c b i ≤ A c b j
  shift : ∀ b < depth, ShiftRows (R b) (R (b+1)) (M b)
  top : ∀ c ∈ s, ∀ i, Y c depth i ≤ A c depth i
  step : ∀ c ∈ s, ∀ b < depth, ∀ v, OrderedVec (R (b+1)) v →
    (∀ j, Y c (b+1) j ≤ v j) → ∀ i, (d : ℚ) * Y c b i ≤
      (d : ℚ) * A c b i + ∑ j, (M b i j : ℚ) * v j
  last : ∀ i, ∑ c ∈ s, A c depth i ≤ V depth i
  row : ∀ b < depth, ∀ i,
    d * (∑ c ∈ s, A c b i) + ∑ j, M b i j * V (b+1) j ≤ d * V b i
  cap : ∑ i ∈ range init.length, init.getD i 0 * V 0 (read i) ≤ n

theorem OrderedBill.paid {s : Finset Case} {n : ℕ} (p : OrderedBill S s n) :
    (∑ c ∈ s, ∑ x ∈ S.family.toPaths.members selected c,
      avg (fun a => avg (S.family.toPaths.mass x a))) ≤
      handoff * ((n : ℚ) / denom k q)
```

Apply prefix_members at m equal to the list length. Use getD at
i.val for the initial weight and read i.val to project both Y and V.
For pay take h from physical. After h.bound use monotonicity under
positive handoff and denominator. Expand Inputs.exactValue by
rat_sum, replace h.p.initial by init, and turn the Fin sum into
a range sum with Fin.sum_univ_eq_sum_range. Apply the pointwise
part of physical using mem_range and nonnegative initial weights.
For bound specialize ordered_pool to read i.val. For cap the same
Fin sum conversion gives p.cap.

```lean
theorem ordered_tickets
    (data : ∀ (k : Fin 3) (i : Fin 28) (_lo : 4 ≤ i.val+1),
      ∃ S : Source k (i.val+1),
        let q := i.val+1
        let C := cases selected k q
        let key := bandKey k q
        ∀ g ∈ C.image key,
          Nonempty (OrderedBill S (C.filter (fun c => key c = g))
            (grant (C.image key) (quota k q) (proposedShares k q) g))) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2
```

Apply proposal_tickets to the same S and use paid on each witness.
No kernel or stored per-case rounded numeral is a premise. The bill
fields are real obligations, including physical coverage, the cut at
the first date, linear step, shift and integer inequalities. This
consumer alone proves no instance of the final bound.
