# Linear majorant for an actual rational prefix row

Work in Bands, importing InteriorBandAdvSum, opening Finset,
Uniform2752InteriorBandValue and Uniform2752InteriorBandTargets.
The right child only needs to dominate both actual child values.
Requiring the actual right child to be larger would need an extra
proof about the exact suffix even though its rounded bound is ordered.

```lean
variable {n : ℕ}

def atom (i : Fin n) (a : ℕ) (j : Fin n) := if j = i then a else 0

def linearEntry (l r : ℕ → Bool → Fin n) (m : Bool) (e : Entry) (j : Fin n) :=
  atom (l e.h m) e.a j + atom (r e.h m) (e.b + e.t) j +
  (atom (l e.h false) e.x j + atom (r e.h false) (e.y + e.z) j)

def linearRow (l r : ℕ → Bool → Fin n) (m : Bool) (es : List Entry) (j : Fin n) :=
  (es.map fun e => linearEntry l r m e j).sum

theorem linear_upper (l r : ℕ → Bool → Fin n) (m : Bool)
    (L R : QVec) (es : List Entry) (X : Fin n → ℚ)
    (bound : ∀ e ∈ es, ∀ b : Bool,
      component b (qat L e.h) ≤ X (l e.h b) ∧
      max (component b (qat L e.h)) (component b (qat R e.h)) ≤ X (r e.h b)) :
    component m (qadvRow L R es) ≤ ∑ j, (linearRow l r m es j : ℚ) * X j
```

The atom dot product equals a times X i by sum_ite, since i is
in univ. Distribute the four-term entry sum before evaluating the
atoms. No distinctness is required even when m is false and two
indices coincide. For any b, write u,v for the two child components
and U,V for their indexed X values. Then

    a·u + b'·v + t·max(u,v) ≤ a·U + (b'+t)·V

by the two bounds and v ≤ max(u,v), multiplying only by naturals.
Apply this once at m with a,b,t and once at false with x,y,z. Add
the results, unfolding contribution and splitting on m. Induct on
the entry list using adv_cons and the component of addPair, expanding
the dot of the cons by Nat.cast_add, add_mul and sum_add_distrib.
The empty row is zero. Repeated destinations and absent entries
need no side conditions.

Use linearRow as M b i in prefix_sum. Given ordered upper values at
the next block, the max bound follows by max_le from the individual
child bounds and X (l h b) ≤ X (r h b). Taking the current rational
majorant equal to its linear dot divided by positive d gives the
required step for a plain block. The injection at the first date is
separate. Arbitrary maps l,r are permitted only with bound proved
at every used destination. This argument alone does not supply
the ordering propagation or the physical row bounds.
