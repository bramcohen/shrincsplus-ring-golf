# The exact capacity needed by joint_of_kernel

Use d567274d44 and the namespace InteriorFold.Bands. The bound in
LowGaps.joint uses the original 2530580843 ticks. A certificate
for that particular route need not compare two kernels separately
at all 9704 cases. There is an exact test on 75 pairs.

```lean
def bookKernel : Kernel := fun k q c _ => xOf (bandsAt k q) c

def capacity (k : Fin 3) (q : ℕ) :=
  ∑ c ∈ cases selected k q, kernelCost bookKernel k q c

def Room : Prop :=
  ∀ (k : Fin 3) (q : ℕ), 4 ≤ q → q ≤ 28 →
    prob q (fun a r => interiorD k q a r ∧ Helpers.A k q a r) ≤ capacity k q

def shareAt (k : Fin 3) (q : ℕ) (c : Case) : ℚ :=
  if capacity k q = 0 then 1 else kernelCost bookKernel k q c / capacity k q

def pooled : Schedule := fun k q c a r =>
  shareAt k q c * Masks.ind (interiorD k q a r ∧ Helpers.A k q a r)

theorem bookCertified : Certified bookKernel
theorem pooledPos : ∀ k n, ∀ c ∈ cases selected k n, ∀ a r, 0 ≤ pooled k n c a r
theorem pooledDom : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
    interiorD k (i.val+1) a r → Helpers.A k (i.val+1) a r →
      1 ≤ ∑ c ∈ cases selected k (i.val+1), pooled k (i.val+1) c a r
theorem pooledSound (h : Room) : Sound bookKernel pooled

theorem jointOfRoom (h : Room) :
    2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843
```

Every cost is nonnegative, and the book kernel is certified by
reflexivity even when the predecessor differs. At positive capacity
the shares sum to one. At zero capacity the case (false,q,1) is
always present, since the plan always appends q to the list of
caps. Its unit share alone suffices. Thus positivity and dominance
are unconditional, even when the draw is impossible.

Averaging the schedule twice gives share times event probability.
Multiply Room by the nonnegative share. The resulting right side
equals the booked case cost at nonzero capacity, and is zero at
zero capacity. This proves Sound. Apply joint_of_kernel verbatim.
No change to the price sheet or to the kernel interface is needed.

## Necessity

```lean
theorem roomNecessary {f : Kernel} {s : Schedule}
    (pos : ∀ k n, ∀ c ∈ cases selected k n, ∀ a r, 0 ≤ s k n c a r)
    (dom : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
      interiorD k (i.val+1) a r → Helpers.A k (i.val+1) a r →
        1 ≤ ∑ c ∈ cases selected k (i.val+1), s k (i.val+1) c a r)
    (sound : Sound f s) (cert : Certified f) : Room
```

Bound the event indicator by the sum using dom on hits and pos
on misses. Average twice and commute each finite sum. On each
case use Sound.hX at index q−1. By definition its right side
is the booked case cost. This proves necessity for any choice of
kernel or schedule, including zero capacities.

For the separate trace argument in JointMenu2752, it now suffices
to compare handoff times the sum of kernel costs to capacity per
pair. A total weighted bound alone does not imply this comparison.
The construction settles the exact schedule interface subject to
the remaining probability estimate.
