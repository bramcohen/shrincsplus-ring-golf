# Pay a cohort once per destination with the correct peak

Import Uniform2754OrdinaryHistoryProbePickBandsCohorts. Use its
Cohorts namespace, opens and finite H variables. For a fixed source
the new cohort counts recover the number of activations, so the
updated peak can be evaluated after collecting all routes to the same
destination. This needs no equality of transition laws at different
sources with the same counts.

```lean
def target (b : ℕ) (g : H → Status) (r : H → Run) :=
  (state b g).advance (live (moved b g r)).card (activations g r) (late b g r)

def arrivals (s z : Counts) := z.lit + z.one - s.lit

theorem recover (valid : Well b g) (mem : r ∈ Wide.available u b g) :
    arrivals (state b g) (target b g r) = activations g r

def massTo (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask) (z : Counts) :=
  ∑ r ∈ Wide.available u b.val g with target b.val g r = z, transition g u b m r

theorem roll_fibres (b : Fin 11) (valid : Well b.val g) (u k a : ℕ)
    (m : Mask) (V : Weight) :
    roll g u k b m (fun j n t =>
      V (b.val+1) (max a n) ((state b.val g).advance j n t)) =
    ∑ z ∈ (Wide.available u b.val g).image (target b.val g),
      massTo g u b m z *
        (if arrivals (state b.val g) z < k then
          V (b.val+1) (max a (arrivals (state b.val g) z)) z else 0)
```

The new live set lies inside the union of the old live set and entered
by allActive. Its cardinal j is at most their cardinal sum, which is
s.lit+n by definition. This inequality is necessary because subtraction
is truncated. Therefore j+(s.lit+n−j)−s.lit=n. Without the inequality,
s.lit=n=0 and j=1 gives the wrong answer. No support test is needed for
this particular equality. The earlier updated theorem still needs the
nonzero transition premise to identify target with the actual history.

Partition Wide.available by target using sum_fiberwise_of_maps_to
with mem_image_of_mem. On each fibre, recover substitutes the common
arrival count in the threshold and the maximum. Expand massTo and
sum_mul to finish by sum_congr. Use roll_fibres with m empty in
Certificate.step. Leave Certificate.finish, initial and empty bounds
and all OutsideTriple exceptions unchanged. There is no rounding or
new fee. The right side does not authorize replacing the mass by one
sample history. A bound uniform in histories needs a separate proof.
