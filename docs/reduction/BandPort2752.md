# From generated rows to the packed hM1 input at 2,752

Proposed Lean terms against `7b845903b7`, unbuilt. Use the same
selected plan and [PathsAt schedule](BandSchedule2752.md) throughout.
The primary route pays each trace fibre once and converts to ticks
after summing cases, once per width and load. Sections 1–3 suffice.
The per-case comparison and its two distinct joint bounds remain
as a fallback in §§4–6.

## 1. Schedule and cover

```lean
import Uniform2752InteriorBandProgramSound
import Uniform2752LocalFourHM1Fold

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
namespace InteriorFold.Bands.Port

abbrev Table := Fin 3 → ℕ → List TickRow
abbrev bill : ℚ := Ordinary2754.Triple.Repair.Lag.Physical.totalCost
  Ordinary2754.Triple.Repair.Lag.Physical.exactRows

variable {I : Fin 3 → ℕ → Type}

def Covers (p : ∀ k q, PathsAt (I k q) k q) : Prop :=
  ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
    interiorD k (i.val+1) a r → Helpers.A k (i.val+1) a r →
      1 ≤ ∑ x ∈ (p k (i.val+1)).paths, (p k (i.val+1)).mass x a r
```

Use [BandCover](BandCover2752.md) for Covers. The same p must be
used on both sides of the comparison. In the Lean excerpts below,
read the blocks in order in the open namespace, closing it after
the last declaration used.

## 2. Primary route through 75 pair bounds

Use the actual [unconditional path mean](../../src/Uniform2752InteriorBandSchedule.lean)
for price. The local cost comparison is reflexive. For each selected
case supply one [BandProof](../../src/Uniform2752InteriorBandProgramSound.lean).
Its pay field requires, for **each entire trace fibre**, the sum over
all matching descriptions x of

    avg (fun a => avg ((p k q).mass x a)) · D,    D = (16·2^k)^q · 2^200,

bounded by a single Program.charge. This includes all labels, orders
and alternative indices in the fibre. Equivalently put the finite sum
inside the two averages by avg_fsum twice. It is insufficient to
bound each member separately by that same charge.
[Checked.price_bound](../../src/Uniform2752InteriorBandTraces.lean)
sums the fibres once. The recurrence and eval fields still need to
identify the case value at the actual predecessor.

```lean
def DrawPaid (p : ∀ k q, PathsAt (I k q) k q) (f : Kernel) : Prop :=
  ∀ k q, 4 ≤ q → q ≤ 28 → ∀ c ∈ cases selected k q,
    ∃ (X J : Type) (_ : Fintype X) (_ : Fintype J),
      Nonempty (BandProof X J (p k q) c
        (fun x => avg (fun a => avg ((p k q).mass x a))) f)

theorem paidSound (p : ∀ k q, PathsAt (I k q) k q)
    {f : Kernel} (paid : DrawPaid p f) :
    Sound f (fun k q => (p k q).sched selected) :=
  sound_of_programs p f
    (fun k q _ x => avg (fun a => avg ((p k q).mass x a)))
    (fun _ _ _ _ _ _ _ _ => le_rfl) paid

def pairY (f : Kernel) (k : Fin 3) (q : ℕ) : ℕ :=
  ∑ c ∈ cases selected k q, f k q c (previous k q c)

def PairBound (f : Kernel) (cs : Fin 3 → ℕ → ℕ) : Prop :=
  ∀ (k : Fin 3) (q : ℕ), 4 ≤ q → q ≤ 28 →
    W k q * ((pairY f k q : ℚ) / ((16 * 2^k.val : ℚ)^q * 2^200)) ≤ cs k q

theorem onePair (f : Kernel) (k : Fin 3) (q : ℕ) {a b y t : ℕ}
    (hb : 0 < b) (hw : W k q = (a : ℚ) / b)
    (sumBound : pairY f k q ≤ y)
    (arith : a * y ≤ t * b * ((16 * 2^k.val)^q * 2^200)) :
    W k q * ((pairY f k q : ℚ) / ((16 * 2^k.val : ℚ)^q * 2^200)) ≤ t :=
  tick_of_nat k q hb hw ((Nat.mul_le_mul_left a sumBound).trans arith)

theorem pairHcs (p : ∀ k q, PathsAt (I k q) k q) (cover : Covers p)
    {f : Kernel} (hf : Sound f (fun k q => (p k q).sched selected))
    {cs : Fin 3 → ℕ → ℕ} (wt : PairBound f cs)
    (k : Fin 3) (i : Fin 28) (lo : 4 ≤ i.val + 1) :
    W k (i.val+1) * prob (i.val+1) (fun a r =>
      interiorD k (i.val+1) a r ∧ Helpers.A k (i.val+1) a r) ≤ cs k (i.val+1) := by
  let q := i.val+1
  have hi : q ≤ 28 := by
    change i.val+1 ≤ 28
    omega
  let s := (p k q).sched selected
  have h : prob q (fun a r => interiorD k q a r ∧ Helpers.A k q a r) ≤
      ∑ c ∈ cases selected k q, avg (fun a => avg (s c a)) := by
    unfold prob
    rw [← avg_fsum]
    refine avgMono fun a => ?_
    rw [← avg_fsum]
    refine avgMono fun r => ?_
    unfold Masks.ind
    split_ifs with hE
    · exact (p k q).dom selected (Nat.succ_pos _) a r (cover k i lo a r hE.1 hE.2)
    · exact sum_nonneg fun c _ => (p k q).nonneg selected c a r
  refine le_trans ?_ (wt k q lo hi)
  refine mul_le_mul_of_nonneg_left ?_ (W_nonneg k q)
  refine h.trans ?_
  rw [pairY, Nat.cast_sum, Finset.sum_div]
  exact sum_le_sum (hf k q lo hi)

def PairTotal (cs : Fin 3 → ℕ → ℕ) (N : ℚ) : Prop :=
  (∑ k : Fin 3, ∑ i : Fin 28, (if 4 ≤ i.val + 1 then
    (spillTicks k (i.val+1) : ℚ) + cs k (i.val+1) else 0)) ≤ N

theorem jointPairs (p : ∀ k q, PathsAt (I k q) k q) (cover : Covers p)
    {f : Kernel} (paid : DrawPaid p f)
    {cs : Fin 3 → ℕ → ℕ} {N : ℚ} (wt : PairBound f cs)
    (tot : PairTotal cs N) : 2^20 * bill ≤ N :=
  joint_of_rows Helpers.A Helpers.B₁ Helpers.B₂ Helpers.B₃ Helpers.B₄
    Helpers.h₁ Helpers.h₂ Helpers.h₃ Helpers.h₄ Helpers.cover
    (fun k q => (spillTicks k q : ℚ)) (fun k q => (cs k q : ℚ))
    spill_ceil (pairHcs p cover (paidSound p paid) wt) tot
```

Here [joint_of_rows](../../src/Uniform2752InteriorFoldRows.lean)
takes pairHcs as hcs. At fixed k,q the common D lets the sum of
the kernel costs equal pairY/D before any tick rounding. For W=a/b
with b positive, check just

    a · pairY ≤ cs · b · ((16·2^k)^q · 2^200)

in naturals and use [tick_of_nat](../../src/Uniform2752InteriorFoldTickDefs.lean)
with the existing weight_k_q. Only the sum of the computed values
must fit. Neither Certified nor an xOf comparison is used here.
The physical checks per case remain. A scalar read from a file
must still be proved to bound pairY for that very f. For instance
at k = 1, q = 4 take y = 44723738485871201550645592 and t = 125.
Apply onePair with weight_1_4, the proof of sumBound for the
concrete kernel and the literal arithmetic by decide +kernel.

Use the affine files described in §4. With the same work directory
as the generator, run
`python3 -I -B docs/reduction/scripts/BandPairs2752.py --work DIR --rows`.
The [exact script](scripts/BandPairs2752.py) verifies all four hashes,
reconstructs the groups, reads the exact Lean fractions, and emits
k, q, sum of Y, pair ceiling and original tickSum. Use its fourth
column as cs on the 75 active pairs and zero elsewhere. Generate
PairTotal by the same cast from natural sums as
[total](../../src/Uniform2752InteriorBandTicks.lean), now with cs
in place of tickSum and no inner case sum.

The sum of pair ceilings is 2,220,768,243. Add 3,752,528 spill ticks
once to get **2,224,520,771**, saving 4,904 ticks. All 75 pair
ceilings are also below the original tickSum. The least margin is
31 at width 32, q = 4 (125 versus 156). Thus if the old total
suffices, use cs = tickSum with totalNat cast to rationals. That
choice gives only 2,530,580,843 as the joint ceiling and requires
the corresponding lower F, as in [BandBalance §3](BandBalance2752.md#3-reallocating-to-retained-instead).

## 3. The 75-pair hM1 application

```lean
section
open Ordinary2754.Triple.Repair.Lag.Physical

theorem fromTicks {F N : ℚ} (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
    (retain : (∑ i : Fin 26, Ordinary2754.retainedAt i) ≤ F + 123/1000)
    (joint : 2^20 * bill ≤ N) (late : lateSum ≤ 1144)
    (room : F + N/2^20 + 1144 ≤ 47115/10) :
    10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375 := by
  have hj : bill ≤ N/2^20 :=
    (le_div_iff₀ (by norm_num : (0 : ℚ) < 2^20)).mpr
      (by rw [mul_comm]; exact joint)
  exact hM1_of_balance S hS retain hj late room

theorem affinePairs (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
    (retain : (∑ i : Fin 26, Ordinary2754.retainedAt i) ≤
      1446026997566/10^9 + 123/1000)
    (late : lateSum ≤ 1144)
    (p : ∀ k q, PathsAt (I k q) k q) (cover : Covers p)
    {f : Kernel} (paid : DrawPaid p f)
    {cs : Fin 3 → ℕ → ℕ} (wt : PairBound f cs)
    (tot : PairTotal cs 2224520771) :
    10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375 :=
  fromTicks (F := 1446026997566/10^9) (N := 2224520771)
    S hS retain (jointPairs p cover paid wt tot) late (by norm_num)
end
```

Use affinePairs in the hM1 slot of
[the security application](../../src/Uniform2752SecurityInputsFold.lean)
with its same sheet and scale proof. This retains the F cap of
[BandAffine](BandAffine2752.md) and gains 4904/2^20 in balance slack.

## 4. Fallback through individual cases

[joint_of_kernel](../../src/Uniform2752InteriorBandAssembly.lean)
closes at 2,530,580,843 ticks even if the kernel strictly improves
every band. To retain the smaller per-case total use jointRows
below via [joint_of_route](../../src/Uniform2752InteriorBandRoute.lean).

```lean
def Checks (rs : Table) (f : Kernel) : Prop :=
  ∀ (k : Fin 3) (q : ℕ), 4 ≤ q → q ≤ 28 → ∀ c ∈ cases selected k q,
    f k q c (previous k q c) ≤ xOf (rs k q) c

theorem oldCertified {rs : Table} {f : Kernel} (h : Checks rs f)
    (cmp : ∀ (k : Fin 3) (q : ℕ), 4 ≤ q → q ≤ 28 → ∀ c ∈ cases selected k q,
      xOf (rs k q) c ≤ xOf (bandsAt k q) c) : Certified f :=
  fun k q lo hi c hc => (h k q lo hi c hc).trans (cmp k q lo hi c hc)

theorem fixedJoint (p : ∀ k q, PathsAt (I k q) k q) (cover : Covers p)
    {f : Kernel} (hf : Sound f (fun k q => (p k q).sched selected))
    (cert : Certified f) : 2^20 * bill ≤ 2530580843 :=
  joint_of_kernel (f := f) (sched := fun k q => (p k q).sched selected)
    (fun k q c _ => (p k q).nonneg selected c)
    (fun k i lo a r hd ha =>
      (p k (i.val+1)).dom selected (by omega) a r (cover k i lo a r hd ha))
    hf cert
```

Sound can also be the term
`sound_of_programs p f price cost proofs` from
[ProgramSound](../../src/Uniform2752InteriorBandProgramSound.lean).
Its BandProof.eval identifies the rounded value with the same
kernel at the selected predecessor. BandProof.pay bounds the sum
of prices per trace after multiplication by the common denominator.
These are physical proof obligations. Numerical row checks alone
cannot supply them.

Checks bandsAt f is definitionally Certified f. For other tables the
optional oldCertified needs **per-case** comparison. A smaller total
does not imply cmp. Neither cmp nor fixedJoint is needed below.
### Read the per-case comparison

The [generator](scripts/Uniform2754WorkerThreeInteriorCheap.py) profile
is **affine** (20 bits, strict guard growth). Use the four verified
`affine/part0` through `part3` files of the
[integer replay](Uniform2754WorkerThreeInteriorCheap.md).
The group index i is zero-based in
[Frozen.groups](scripts/Uniform2752InteriorFrozen.py) order.
Read q in LOADS order, then k = 0,1,2 with u = 16·2^k, then
branch false followed by true, then increasing date in dates k branch.
Thus the width blocks have lengths 50, 51, 52 for each load.
Each has 27 false dates and 23+k true dates.
Equivalently, at zero-based load index d the group number is

    i = 153d + (0,50,101)[k] + (j−1 if false else 27+j−(5−k)).

For example group 1964 has d=12, q=4, k=2, branch true, j=3.
Its row at e=4 has predecessor zero. For a line of four
decimal integers `i e Y ticks` in file number i mod 4, recover
(k,q,branch,j) by this ordering. Read the digit from the
[selected plan](../../src/Uniform2752InteriorBandPlan.lean) and
enumerate its caps in increasing order. Resolve by (i,e), checking
each such key exactly once and rejecting leftovers, just as in
[collect](scripts/Uniform2752InteriorBandTicks.py). A temporary
three-column shard split by load requires the combiner first.

For this fallback write `(branch,e,j,Y,ticks)` in the new rs k q. Keep the original
bandsAt for comparison. In a separate namespace generate fresh
load modules and an aggregate table, using 2220773147 in collect
and 2224525675 throughout final_module. Retain the original plan
and weight fractions. Stop the new aggregate module after total.
Use jointRows below to consume its output. If replacing the original rows in place, all
downstream literal totals including joint_of_kernel must be
updated together. The terms below assume separate tables.

Each [TickRow](../../src/Uniform2752InteriorFoldTickDefs.lean) is
`(branch, e, j, X, ticks)`. Normalize generated rows to this order.
A [case](../../src/Uniform2752InteriorBands.lean) is (branch, e, j).
For the selected menu digit at (k,q,branch,j), previous is the
largest cap strictly smaller than e, default zero. Supply that
argument to the evaluator. The two extra exits in the first
width-16 block are internal to the evaluation. Adding two to the
row key or its predecessor would change the lookup.

Here is a check on each selected case. Read the same first matching
row as xOf and tOf. Reject missing rows, including at zero cost.
For example the original selected table has 9 zero numerators in
9,704 cases. Of those 9,704 keys, 5,879 have nonzero predecessor.

```lean
def hit (rs : List TickRow) (c : Case) (n : ℕ) : Bool :=
  match rs.find? (fun r => r.key == c) with
  | some r => decide (n ≤ r.2.2.2.1)
  | none => false

theorem hit_le {rs : List TickRow} {c : Case} {n : ℕ}
    (h : hit rs c n = true) : n ≤ xOf rs c := by
  unfold hit at h
  unfold xOf
  cases he : rs.find? (fun r => r.key == c) with
  | none => simp [he] at h
  | some r => simpa [he] using h

theorem checked {rs : Table} {f : Kernel}
    (rows : ∀ (k : Fin 3) (q : ℕ), 4 ≤ q → q ≤ 28 →
      ∀ c ∈ cases selected k q,
        hit (rs k q) c (f k q c (previous k q c)) = true) :
    Checks rs f :=
  fun k q lo hi c hc => hit_le (rows k q lo hi c hc)

theorem certifiedRows {f : Kernel}
    (rows : ∀ (k : Fin 3) (q : ℕ), 4 ≤ q → q ≤ 28 →
      ∀ c ∈ cases selected k q,
        hit (bandsAt k q) c (f k q c (previous k q c)) = true) :
    Certified f :=
  checked (rs := bandsAt) (f := f) rows
```

Discharge rows one width and load at a time, using the same 75
branches as [checkTicks](../../src/Uniform2752InteriorBandTicks.lean).
In each branch quantify over selected cases, so the check cannot
succeed just by iterating over a short output list. Where the
numerator is first computed by a separate lemma, rewrite the
kernel by that equality before checking hit. For an option-valued
evaluator use the equality to `some n` of
[Inputs.roundedValue](../../src/Uniform2752InteriorBandProgram.lean).
Never infer a zero kernel value from a failed evaluation. Where
the evaluation gives an upper bound instead of equality, compose
that inequality with hit_le by transitivity. For a loader writing
the same X as the kernel output, the comparison is reflexive only
after the key, predecessor and lookup have been identified.

An alternative when the evaluator is linked by BandProof.eval is
to take the kernel itself from the generated table. This places
the computation obligation on the equality to `some Y` in each
physical proof. At an incorrect predecessor the value below is
unused.

```lean
def rowKernel (rs : Table) : Kernel := fun k q c p =>
  if p = previous k q c then xOf (rs k q) c else 0

theorem rowChecks (rs : Table) : Checks rs (rowKernel rs) := by
  intro k q lo hi c hc
  simp [rowKernel]

theorem rowEval {rs : Table} {k : Fin 3} {q : ℕ} {c : Case} {n : ℕ}
    {inputs : Inputs} (ev : inputs.roundedValue = some n)
    (lookup : xOf (rs k q) c = n) :
    inputs.roundedValue = some (rowKernel rs k q c (previous k q c)) := by
  simpa [rowKernel, lookup] using ev

theorem rowCertified (rs : Table)
    (cmp : ∀ (k : Fin 3) (q : ℕ), 4 ≤ q → q ≤ 28 → ∀ c ∈ cases selected k q,
      xOf (rs k q) c ≤ xOf (bandsAt k q) c) :
    Certified (rowKernel rs) :=
  oldCertified (rowChecks rs) cmp
```

For cmp generate, at each literal k,q, the proposition
`∀ c ∈ cases selected k q, xOf newRows c ≤ xOf oldRows c`
with the two concrete lists for that pair. A proposed proof is
`by decide +kernel` as in check_0_4. Dispatch these by interval_cases
on the width value and load, in k-major and increasing q order
as in checkTicks. This is the comparison Y ≤ X made in
Band.compute, including Y = 0 at every old zero. In this version
require a successful row lookup separately when establishing eval.
rowChecks by itself is just reflexivity and gives no evidence for
the recurrence, the choice of profile or any price bound.

## 5. Carry the new total to the joint bound

```lean
def X (rs : Table) (k : Fin 3) (q : ℕ) (c : Case) : ℚ := xOf (rs k q) c
def T (rs : Table) (k : Fin 3) (q : ℕ) (c : Case) : ℚ := tOf (rs k q) c

def Weighed (rs : Table) : Prop :=
  ∀ (k : Fin 3) (q : ℕ), 4 ≤ q → q ≤ 28 → ∀ c ∈ cases selected k q,
    W k q * (X rs k q c / ((16 * 2^k.val : ℚ)^q * 2^200)) ≤ T rs k q c

def Total (rs : Table) (N : ℚ) : Prop :=
  (∑ k : Fin 3, ∑ i : Fin 28, (if 4 ≤ i.val + 1 then
    (spillTicks k (i.val+1) : ℚ) +
      ∑ c ∈ cases selected k (i.val+1), T rs k (i.val+1) c else 0)) ≤ N

theorem jointRows (p : ∀ k q, PathsAt (I k q) k q) (cover : Covers p)
    {f : Kernel} (hf : Sound f (fun k q => (p k q).sched selected))
    {rs : Table} {N : ℚ} (cert : Checks rs f) (wt : Weighed rs)
    (tot : Total rs N) : 2^20 * bill ≤ N := by
  refine joint_of_route selected (fun k q => (p k q).sched selected)
    (fun k q c _ => (p k q).nonneg selected c)
    (fun k i lo a r hd ha =>
      (p k (i.val+1)).dom selected (by omega) a r (cover k i lo a r hd ha))
    (X rs) (T rs) ?_ (fun k i lo => wt k (i.val+1) lo (by omega)) tot
  intro k i lo c hc
  have hi : i.val + 1 ≤ 28 := by omega
  refine (hf k _ lo hi c hc).trans ?_
  unfold kernelCost X
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (cert k _ lo hi c hc))
    (by positivity)
```

This is [Sound.hX](../../src/Uniform2752InteriorBandAssembly.lean)
with a different right numerator. For Weighed reuse the exact
weight fractions and [tick_of_nat](../../src/Uniform2752InteriorFoldTickDefs.lean).
Prove each cleared comparison and each sum over the actual
`cases selected k q` with the new table. Follow
[the load-four instance](../../src/Uniform2752InteriorBandTicks_q4.lean)
and the [total proof](../../src/Uniform2752InteriorBandTicks.lean)
with changed row sums. The sum includes spill once per active
width and load. For the original table, the types reduce to those
of checkTicks and total.

## 6. Fallback hM1 balance

```lean
open Ordinary2754.Triple.Repair.Lag.Physical

theorem affine (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
    (retain : (∑ i : Fin 26, Ordinary2754.retainedAt i) ≤
      1446026997566/10^9 + 123/1000)
    (late : lateSum ≤ 1144)
    (p : ∀ k q, PathsAt (I k q) k q) (cover : Covers p)
    {f : Kernel} (hf : Sound f (fun k q => (p k q).sched selected))
    {rs : Table} (cert : Checks rs f) (wt : Weighed rs)
    (tot : Total rs 2224525675) :
    10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375 :=
  fromTicks (F := 1446026997566/10^9) (N := 2224525675)
    S hS retain (jointRows p cover hf cert wt tot) late (by norm_num)

end InteriorFold.Bands.Port
end
end Short2755.Primary.RootGame.Alias29.Reentry
```

At the final [security application](../../src/Uniform2752SecurityInputsFold.lean)
supply [affine](BandAffine2752.md) with the same sheet and scale proof in the hM1 slot.
At 2,224,525,675 ticks the balance margin is 457/2048000000000.
The direct J bound is 2224525675/2^20. Rounding to 2121.473003
before applying fromTicks would lose the margin. Of the total,
2,220,773,147 are band ticks and 3,752,528 are spill ticks.

For the earlier 15-bit binary profile, substitute 2278702757 for
N and 1394359705924/10^9 for F throughout affine, using the binary
kernel and checks. The [direct balance](BandPacked2752.md#using-hm1_of_balance-directly)
then holds at exact ticks. With only J ≤ 2173.140295 reduce F to
1394.359705 and invoke hM1_of_balance directly.
