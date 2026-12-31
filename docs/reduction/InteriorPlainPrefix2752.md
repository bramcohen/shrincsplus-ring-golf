# Apply the ordered linear row to a physical prefix

In History with Bands, Uniform2752InteriorBandValue and
Uniform2752InteriorBandTargets open, use the ordered and linear
modules at fa50dbc69 together with InteriorBandStateAt.

```lean
theorem plain_prefix {n : ℕ} {p : Inputs} {b : ℕ} {B : BlockIn} {fi : FlagIn}
    (hd : 0 < p.den) (hb : b < 11) (atB : p.blocks[10-b]? = some B)
    (nd : (B.flags.map FlagIn.f).Nodup) (hf : fi ∈ B.flags) (plain : B.first = false)
    (c : ℕ) (m : Bool) (l r : ℕ → Bool → Fin n)
    {P : Fin n → Fin n → Prop} {v : Fin n → ℚ} (ord : OrderedVec P v)
    (pair : ∀ e ∈ fi.plain.getD c [], ∀ a, P (l e.h a) (r e.h a))
    (left : ∀ e ∈ fi.plain.getD c [], ∀ a,
      component a (qat (p.vector (b+1) 0 (2*fi.f%8)) e.h) ≤ v (l e.h a))
    (right : ∀ e ∈ fi.plain.getD c [], ∀ a,
      component a (qat (p.vector (b+1) 0 ((2*fi.f+1)%8)) e.h) ≤ v (r e.h a)) :
    (p.den : ℚ) * component m (qat (p.vector b 0 fi.f) c) ≤
      ∑ j, (linearRow l r m (fi.plain.getD c []) j : ℚ) * v j
```

Rewrite Inputs.plain_vector hb atB nd hf, flagResult, plain,
plain_at, then cancel the positive denominator. Apply linear_upper.
At each destination the left component bound is definitionally left.
Chain that with ord.2 at pair to get the left component below the
right majorant. Use max_le. For the right component unfold children
and split on qlookup of the right successor in (p.stateAt (b+1)).1.
With some, use right after unfolding Inputs.vector. With none, the
executable children function defaults to the left vector. Use the
left component below the right majorant, even though the missing
vector in Inputs.vector itself defaults to the empty list.

This applies directly in OrderedBill.step before a first date.
Take Y to read the exact unscaled vector, so left and right are
projections of the hypothesis that v dominates the next Y, with
the addresses of the child components. For these rows A is zero
and d is p.den. At b=0 the readout agrees with outputVec by
Inputs.first_vector and Ends.blocks. No change vector enters the
plain projection. The injection bound at the first date is distinct.
