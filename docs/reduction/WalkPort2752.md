# Natural Walk supplier statements at 2,752

Port specification at `744e4ee9d0`. The [generator](scripts/WalkPort2752.py)
expands the block below into 69 width statements, 162 pairs of tests
and storage bounds, nine check assemblers and 23 joined inequalities.
The proposed terms are conditional and have not been built. The
remaining numerical inputs are listed in §3. Loads 3–5 are separate
on the full Walk route. Using the three paid bounds there changes
the budget as described in `RetainObligations2752.md`.

## 1. Common terms

The two imports supply [joined_eq_sum](../../src/Uniform2754LightJoinedSplit.lean)
through 19 and [joined_large](../../src/Uniform2754LightLargeTickets.lean)
thereafter. Keep the late cuts independent of settingsAt, which
defaults to settings3 above 19. The setup uses binding itself so
the grid and the two thresholds cannot drift between checks and bills.

```lean
import Uniform2754LightJoinedSplit
import Uniform2754LightLargeTickets

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bulk.Capped (grid validated)
open Forward.RoundedRates.Direct.Inverse.LeanBridge (binding)
open WarmCore.Intake (Occupancy)
open WarmCore.Intake.Light (Setup gross eligible)
open WarmCore.Intake.Light.Stream (Saved)
open scoped Classical
noncomputable section
set_option autoImplicit false

def setup (S : Thresholds) (t : Fin 28) (i : Fin 3) : Setup :=
  binding grid (Event.width i) (t.val+1) (S i t).1 (S i t).2

def AtStage (s : Setup) (j : ℕ) : Prop :=
  s.test j = true ∧ HasLight s j

structure StreamInput (s : Setup) (j : ℕ) where
  w : Occupancy
  d : ℕ → ℕ
  fine : List ℕ
  beforeStep : Saved s j w d
  nextW : Occupancy
  nextD : ℕ → ℕ
  afterStep : Saved s (j+1) nextW nextD
  listEq : (List.range (s.q+1)).map (gross (eligible w) s.q) = fine
  fits : ∀ k : Fin (s.q+1), fine[k.val]! + d k.val < 2^192

theorem StreamInput.sound {s : Setup} {j : ℕ} (r : StreamInput s j) :
    AtStage s j :=
  ⟨r.afterStep.passed j (Nat.lt_succ_self j),
   fromSaved r.beforeStep r.listEq r.fits⟩

theorem assemble (S : Thresholds) (t : Fin 28)
    (h : ∀ (i : Fin 3) (j : Fin 6), AtStage (setup S t i) j.val) :
    Check grid S t ∧ ready grid S t := by
  constructor
  · intro _ i
    exact List.all_eq_true.mpr (fun j hj =>
      (h i ⟨j, List.mem_range.mp hj⟩).1)
  · exact fun i j => (h i j).2

def piece (S : Thresholds) (t : Fin 28) (i : Fin 3) (p : ℕ) : ℚ :=
  Load.commonPrice i t * (∑ d, Load.unitCap i *
    finalTicket grid gridUnit i (t.val+1) (S i t).1 (S i t).2 d p) * 10^6

def widthCost (S : Thresholds) (t : Fin 28) (i : Fin 3) : ℚ :=
  ∑ p ∈ range 8, piece S t i p

structure Receipt (S : Thresholds) (t : Fin 28) (i : Fin 3) (n : ℕ) where
  ticks : ℕ → ℕ
  paid : ∀ p ∈ range 8, piece S t i p ≤ (ticks p : ℚ) / 10^9
  room : (∑ p ∈ range 8, ticks p) ≤ n

theorem payPiece {x : ℚ} (a d k : ℕ) (hd : 0 < d)
    (upper : x ≤ (a : ℚ)/d) (ok : a*10^9 ≤ k*d) :
    x ≤ (k : ℚ)/10^9 := by
  apply upper.trans
  rw [div_le_div_iff₀ (by exact_mod_cast hd) (by positivity)]
  exact_mod_cast ok

theorem Receipt.sound {S : Thresholds} {t : Fin 28} {i : Fin 3} {n : ℕ}
    (r : Receipt S t i n) : widthCost S t i ≤ (n : ℚ)/10^9 := by
  unfold widthCost
  refine (sum_le_sum r.paid).trans ?_
  rw [← Finset.sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr r.room) (by positivity)

theorem splitWidths (S : Thresholds) (t : Fin 28) (lo : 3 ≤ t.val+1) :
    (∑ p ∈ range 8, subtotal grid S t p) = ∑ i, widthCost S t i := by
  unfold widthCost
  symm
  rw [Finset.sum_comm]
  symm
  apply sum_congr rfl
  intro p _
  unfold subtotal
  rw [if_neg (show ¬ t.val+1 ≤ 2 by omega), Finset.sum_mul]
  rfl

theorem glue (S : Thresholds) (t : Fin 28) (a b c n : ℕ)
    (lo : 3 ≤ t.val+1)
    (structural : joined t ≤ ∑ p ∈ range 8, subtotal grid S t p)
    (ha : widthCost S t 0 ≤ (a : ℚ)/10^9)
    (hb : widthCost S t 1 ≤ (b : ℚ)/10^9)
    (hc : widthCost S t 2 ≤ (c : ℚ)/10^9)
    (total : a+b+c = n) : joined t ≤ (n : ℚ)/10^9 := by
  rw [splitWidths S t lo, Fin.sum_univ_three] at structural
  refine structural.trans ((add_le_add (add_le_add ha hb) hc).trans_eq ?_)
  rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add, total]
```

## 2. Exact specializations

Run from the repository root.

```sh
python3 -I -B docs/reduction/scripts/WalkPort2752.py
python3 -I -B docs/reduction/scripts/WalkPort2752.py --emit --q 20
```

Omit `--q 20` to emit the full proposal. For load q the three
Receipt arguments in walkQ use t = q−1 and i = 0,1,2. The exact
natural ceilings come from the three width columns of [Walk](Uniform2754WorkerThreeWalk.md),
[Spill](Uniform2754WorkerThreeSpill.md), [HighWalk](Uniform2754WorkerThreeHighWalk.md)
and [LastWalk](Uniform2754WorkerThreeLastWalk.md), read by
[WalkSum](scripts/Uniform2754WorkerThreeWalkSum.py). For instance

```lean
theorem width6u16 (r : Receipt cuts6 5 0 180423) :
    widthCost cuts6 5 0 ≤ 180423/10^9 := r.sound

theorem pair20u16j0 (r : StreamInput (setup cuts20 19 0) 0) :
    AtStage (setup cuts20 19 0) 0 := r.sound
```

The latter setup is binding grid 16 20 1 30160216959361292789537009.
For q ≥ 20 the generator checks both ceilings by exact multiplication
against SixInputs.weight and checks the convention at q = 19 against
the published settings. No equality between two sets of late cuts
is needed. At each late load pass the result of checksQ as the
last argument to walkQ. Given individual StreamInput values, make
the family with `intro i j; fin_cases i <;> fin_cases j` in increasing
(i,j) order. For an independent proof of AtStage, assemble accepts
those 18 proofs directly.

## 3. Inputs still to construct

**Late streams.** For each of the 27 setups, reuse one chain of seven
Saved facts, including the final one at index 6. The
[load 19 example](../../src/Uniform2754ChainRadiusProofJointShiftReplayQ19.lean)
shows the indexing. Use the stream namespace of
[Support](../../src/Uniform2754ChainWarmProofTraceStreamSupport.lean)
and [Debt](../../src/Uniform2754ChainWarmProofTraceStreamDebt.lean).
The following are term patterns at fixed j, with explicit row data
supplied separately.

* Start with `beginAt s`. For a cached initial debt use
  `initial wildEq` with the equality for the initial list.
* From hj use `advance hj (by decide) rowsj`. Here rowsj checks
  `(List.range (s.q+1)).all (part s j wj cachedj) = true`.
  With cached debts the next term is
  `pinned (advance hj (by decide) rowsj) fineAtj lowAtj billAtj`.
  The projection and spill ceilings in the bill must remain separate.
* With hj1 the resulting next fact and fineAtj the map equality,
  use `⟨wj, dj, finej, hj, wj1, dj1, hj1, fineAtj, fitsj⟩`.
  The gross test uses **hj**. The passed test uses **hj1**.
  Split fitsj over k ≤ q for small kernel checks with the cached
  lists. Across all lanes this is 4,050 scalar strict inequalities.
  The stage 6 state needs no seventh HasLight proof.

**Width receipts.** Use [WarmStages](WarmStages2752.md) at each
fixed (q,i). Give ticks by p, reversing b = 7−p. At p = 7 use zero
by the root mask proof. For p < 7 let A be the upper numerator
after adding four separately rounded position results. With
10⁶ commonPrice · unitCap = W/D and
L = 2^192 deckUnit gridUnit i q b take a = W A and d = D L.
For an upper dyadic multiply a or d by the corresponding power
of two. Prove the upper bound on piece by unfolding finalTicket,
summing over positions and multiplying by the nonnegative weight.
Then `payPiece a d k hd upper ok` works at k = ⌈10⁹ a/d⌉.
The 483 upper numerators are the expensive missing proofs.
For a concrete eight-entry ticks list use finite cases on p < 8
for paid, and kernel arithmetic for room. A width sum alone cannot
stand in for these inputs without a separate direct width proof.

The script checks the index counts and sum 103713886858 billionths.
It emits no unchecked constants for a Saved fact or a ticket value.
Adding the separate tight entries 20, 630, 16156 gives 103713903664.
