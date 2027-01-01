import Uniform2752FinalPProductRouteV2
import Uniform2754ChainHistoryGroupRates
import Uniform2754SmallCertified

/-!
Statement and proofs; built by the lead before landing.

Statement first. Full-rank linear survivor continuation (`k + m ≤ 28`, base `2 ^ 768`) and
backward scalar recursion for the 40 Product cells, discharging both `CellCommon.ScalarRootBound`
on the 37 `q ≥ 9` Product cells and full-degree `ChainBins.Spill.Radius` (`cut = 28`) on all
40 Product cells:
* `R768`, `denomBound28`, `templateBound28`, `KeyTree`, `IntTree`, `collapsePlane`,
  `checkCollapsedRows768`, and `template_eq_of_collapsedRows768`:
  collapses the certified 4D digit-difference plane (`Spill.checkedPlane s plane = true`) into
  a balanced binary tree of distinct `(a, b, c, d)` factor quads and extracts
  `Spill.template s k m i = fullLow s k m i` for all `k + m ≤ 28` and `i ≤ k + m` at base `2 ^ 768`;
* `fullDenom`, `exactRad`, `checkBlockStep`, `selected_exactRad_le`, `checkCellRadii`,
  `checkCellScalar`, and `fullRadius_of_cellScalar`:
  common-denominator integer verification of the backward scalar induction
  `T_j(k) ≥ max_{0 ≤ w ≤ q - k} ∑_m C_w(m) ∑_i Y_j(k, m, i) T_{j+1}(i)` from the terminal
  unadjusted guard bound `ChainGuard.seed k (q - k)` (`T_11(k)`), plus full-degree radius bounds
  `Spill.Radius (Event.width k) b s (111 / 100) (T (b + 1)) (fun m => rad b k' m / 2 ^ 244) 28`
  for `k' ≤ 8`;
* `receipt_of_cellScalar` and `scalarRootBound_of_cellScalar`:
  assembles `ChainBins.Receipt (H := Fin q) (Event.width k)` via `Small.scalar_receipt`,
  bridges `Reentry.value` at `(0, 0)` on `Fintype.piFinset (Reentry.rootSet ...)` to
  `coreSetFiber k q z.1 K`, and discharges `hlin` of `scalarRootBound_of_linearBound` to yield
  `CellCommon.ScalarRootBound`.
Namespace `Uniform2754.ChainDetailed.Product`.
Status of pieces: all declarations in this module are status (a) (zero open inputs).
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 10000

namespace Uniform2754.ChainDetailed.Product

open Finset
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29

/-! ### Computable Verifiers for Base-`2^768` Survivor Extraction and Backward Scalar Steps -/

/-- Base `2 ^ 768` for carry-free whole-word survivor extraction across all `k + m ≤ 28`. -/
abbrev R768 : ℕ := 2 ^ 768

/-- Computable boolean `a ≤ b` test via natural subtraction. -/
def natLeBool (a b : ℕ) : Bool :=
  a - b == 0

theorem natLeBool_iff {a b : ℕ} : natLeBool a b = true ↔ a ≤ b :=
  beq_iff_eq.trans Nat.sub_eq_zero_iff_le

/-- Base-`2^768` polynomial encoding `∑_{i=0}^n f i * (2^768)^i`. -/
def lift768 (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Uniform2754.Small.Packed.totalN (fun i => f i * R768 ^ i) (n + 1)

/-- Boolean check that `f i < 2^768` for all `0 ≤ i ≤ n`. -/
def bounded768 (f : ℕ → ℕ) (n : ℕ) : Bool :=
  (List.range (n + 1)).all fun i => natLeBool (f i + 1) R768

/-- Computable grid side `9` (`s = 0, 5`), `8` (`s = 1, 2, 3`), or `10` (`s = 4`). -/
def planeSide : ℕ → ℕ
  | 0 => 9
  | 1 => 8
  | 2 => 8
  | 3 => 8
  | 4 => 10
  | _ => 9

/-- Balanced binary lookup tree of distinct `(a, b, c, d)` factor quads keyed by `code % 2^72`. -/
inductive KeyTree : Type
  | leaf : ℕ → ℕ → ℕ → ℕ → KeyTree
  | node : ℕ → KeyTree → KeyTree → KeyTree

/-- Structural depth check for `KeyTree`. -/
def KeyTree.wf : ℕ → KeyTree → Bool
  | 0, .leaf _ _ _ _ => true
  | d + 1, .node _ l r => KeyTree.wf d l && KeyTree.wf d r
  | _, _ => false

/-- Binary-search leaf index `< 2^d` for a 72-bit packed key. -/
def KeyTree.find : ℕ → KeyTree → ℕ → ℕ
  | 0, _, _ => 0
  | d + 1, .node split l r, target =>
      if natLeBool split target then 2 ^ d + KeyTree.find d r target
      else KeyTree.find d l target
  | _, _, _ => 0

/-- Read the `(a, b, c, d)` quad stored at leaf `idx < 2^d`. -/
def KeyTree.get : ℕ → KeyTree → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, .leaf a b c d, _ => (a, b, c, d)
  | d + 1, .node _ l r, idx =>
      if natLeBool (2 ^ d) idx then KeyTree.get d r (idx - 2 ^ d)
      else KeyTree.get d l idx
  | _, _, _ => (0, 0, 0, 0)

/-- Sparse integer weight tree matching the shape of a `KeyTree`. -/
inductive IntTree : Type
  | zero : IntTree
  | leaf : ℤ → IntTree
  | node : IntTree → IntTree → IntTree

/-- Add signed weight `δ` at leaf `idx < 2^d`. -/
def IntTree.addAt : ℕ → IntTree → ℕ → ℤ → IntTree
  | 0, .zero, _, δ => .leaf δ
  | 0, .leaf v, _, δ => .leaf (v + δ)
  | 0, t, _, _ => t
  | d + 1, .zero, idx, δ =>
      if natLeBool (2 ^ d) idx then
        .node .zero (IntTree.addAt d .zero (idx - 2 ^ d) δ)
      else
        .node (IntTree.addAt d .zero idx δ) .zero
  | d + 1, .node l r, idx, δ =>
      if natLeBool (2 ^ d) idx then
        .node l (IntTree.addAt d r (idx - 2 ^ d) δ)
      else
        .node (IntTree.addAt d l idx δ) r
  | _ + 1, t, _, _ => t

/-- Evaluate `∑_leaf v_leaf * f (quad_leaf)` over a paired `(KeyTree, IntTree)`. -/
def IntTree.eval (f : ℕ × ℕ × ℕ × ℕ → ℤ) : ℕ → KeyTree → IntTree → ℤ
  | _, _, .zero => 0
  | 0, .leaf a b c d, .leaf v => v * f (a, b, c, d)
  | d + 1, .node _ kl kr, .node tl tr =>
      IntTree.eval f d kl tl + IntTree.eval f d kr tr
  | _, _, _ => 0

/-- Base-`2^768` center factor `(a + 2^768 * b)^k`. -/
def polyCenter768 (k : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : ℤ :=
  ((q.1 : ℤ) + (R768 : ℤ) * (q.2.1 : ℤ)) ^ k

/-- Base-`2^768` entrant factor `(c + 2^768 * d)^m`. -/
def polyEntrant768 (m : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : ℤ :=
  ((q.2.2.1 : ℤ) + (R768 : ℤ) * (q.2.2.2 : ℤ)) ^ m

/-- Base-`2^768` combined factor `(a + 2^768 * b)^k * (c + 2^768 * d)^m`. -/
def polyQuad768 (k m : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : ℤ :=
  polyCenter768 k q * polyEntrant768 m q

/-- Multiply each leaf weight by `(a + 2^768 * b)^k` once per center count `k`. -/
def scaleTreeCenter (k : ℕ) : ℕ → KeyTree → IntTree → IntTree
  | _, _, .zero => .zero
  | 0, .leaf a b _ _, .leaf v =>
      .leaf (v * ((a : ℤ) + (R768 : ℤ) * (b : ℤ)) ^ k)
  | d + 1, .node _ kl kr, .node tl tr =>
      .node (scaleTreeCenter k d kl tl) (scaleTreeCenter k d kr tr)
  | _, _, _ => .zero

/-- Boolean equality on 4-tuples of natural numbers. -/
def quadEqBool (q1 q2 : ℕ × ℕ × ℕ × ℕ) : Bool :=
  (q1.1 == q2.1) && (q1.2.1 == q2.2.1) && (q1.2.2.1 == q2.2.2.1) && (q1.2.2.2 == q2.2.2.2)

/-- Fold `0, 1, ..., n - 1` left-to-right, matching the recursion order of `Dense.isum`. -/
def foldRange {α : Type} (step : α → ℕ → α) (init : α) : ℕ → α
  | 0 => init
  | n + 1 => step (foldRange step init n) n

/-- Insert one 96-bit encoded plane slot into `(ok, tree)`. -/
def collapseCode (depth : ℕ) (kt : KeyTree) (st : Bool × IntTree) (code : ℕ) :
    Bool × IntTree :=
  if !st.1 then st
  else if code == 0 then st
  else
    let q :=
      (Uniform2754.Small.Packed.Profile.part code 0,
       Uniform2754.Small.Packed.Profile.part code 1,
       Uniform2754.Small.Packed.Profile.part code 2,
       Uniform2754.Small.Packed.Profile.part code 3)
    let idx := KeyTree.find depth kt (code % 2 ^ 72)
    if quadEqBool (KeyTree.get depth kt idx) q then
      (true, IntTree.addAt depth st.2 idx (Uniform2754.Small.Packed.Dense.signed code))
    else
      (false, st.2)

/-- Collapse an entire `L^4` digit-difference plane into a `KeyTree`-aligned `IntTree`. -/
def collapsePlane (depth : ℕ) (kt : KeyTree) (L : ℕ)
    (p : Uniform2754.Small.Packed.Dense.Plane) : Bool × IntTree :=
  foldRange (fun st1 x =>
    foldRange (fun st2 y =>
      foldRange (fun st3 z =>
        foldRange (fun st4 w =>
          collapseCode depth kt st4
            (Uniform2754.Small.Packed.Dense.slot (p x y) (z * L + w)))
          st3 L)
        st2 L)
      st1 L)
    (true, .zero) L

/-- Verify all `0 ≤ m ≤ 28 - k` base-`2^768` survivor rows for fixed `(s, k)` against a collapsed tree. -/
def checkCenterRow768 (depth : ℕ) (kt : KeyTree) (it : IntTree)
    (fullLow : Uniform2754.Small.Packed.Low) (s k : ℕ) : Bool :=
  let itK := scaleTreeCenter k depth kt it
  (List.range (29 - k)).all fun m =>
    bounded768 (fullLow s k m) (k + m) &&
      (IntTree.eval (polyEntrant768 m) depth kt itK == (lift768 (fullLow s k m) (k + m) : ℤ))

/-- Verify all `k + m ≤ 28` survivor rows of shape `s` from a collapsed `(ok, it)` pair. -/
def checkCollapsedRows768 (depth : ℕ) (kt : KeyTree) (collapsed : Bool × IntTree)
    (fullLow : Uniform2754.Small.Packed.Low) (s : ℕ) : Bool :=
  KeyTree.wf depth kt && collapsed.1 &&
    (List.range 29).all (fun k => checkCenterRow768 depth kt collapsed.2 fullLow s k)

/-- Full-rank denominator `r * (16 * r)^k * (32768 * r)^m` with no `k + m ≤ 8` cutoff. -/
def fullDenom (u b k' m : ℕ) : ℕ :=
  let r := Uniform2754.Small.Packed.alphabet (Uniform2754.Small.Packed.shape u b)
  r * (16 * r) ^ k' * (32768 * r) ^ m

/-- Linear-time exact binomial coefficient `n.choose k` for fast kernel evaluation. -/
def fastChoose : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => (fastChoose n k * (n + 1)) / (k + 1)

/-- Common `m`-independent denominator for `Y_b(k', m, idx)` at `(u, b, q, k')`. -/
def yCommonDen (u b q k' : ℕ) : ℕ :=
  let r := Uniform2754.Small.Packed.alphabet (Uniform2754.Small.Packed.shape u b)
  r * (16 * r) ^ k' * (32768 * r) ^ (q - k') * 10000 ^ q

/-- Exact integer numerator of `Y_b(k', m, idx) * yCommonDen u b q k'`. -/
def yInt (fullLow : Uniform2754.Small.Packed.Low) (u b q k' m idx : ℕ) : ℕ :=
  if natLeBool idx (k' + m) then
    let r := Uniform2754.Small.Packed.alphabet (Uniform2754.Small.Packed.shape u b)
    let pw := k' + m - idx
    fullLow (Uniform2754.Small.Packed.shape u b) k' m idx *
      (32768 * r) ^ (q - k' - m) * 12321 ^ pw * 10000 ^ (q - pw)
  else 0

/-- Exact integer binomial term for `(i, j)` in `Small.selected` scaled by `d_rate^N * 111^N`. -/
def selPairInt (p d_rate N w i j : ℕ) : ℕ :=
  (d_rate ^ w * 100 ^ w * 111 ^ (N - w)) *
    (fastChoose w i * 4 ^ i) *
    (fastChoose (N - w) j * p ^ j * d_rate ^ (N - w - j))

/-- Summed integer selector weight for total activations `m = i + j` (`0 ≤ m ≤ N`). -/
def selWeightInt (p d_rate N w m : ℕ) : ℕ :=
  Uniform2754.Small.Packed.totalN (fun i =>
    Uniform2754.Small.Packed.totalN (fun j =>
      if i + j == m then selPairInt p d_rate N w i j else 0) (N - w + 1)) (w + 1)

/-- Maximum of `f 0, f 1, ..., f N`. -/
def maxOverW (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | w + 1 => max (maxOverW f w) (f (w + 1))

/-- Unmemoized specification of the `(w, idx)` integer dot product `∑_{m=0}^N c_{w,m} * Y_{m,idx}`. -/
def rowDotInt (fullLow : Uniform2754.Small.Packed.Low) (u b q k' w idx : ℕ) : ℕ :=
  let N := q - k'
  let p := Uniform2754.Small.Packed.num u b
  let d_rate := Uniform2754.Small.Packed.den u b
  Uniform2754.Small.Packed.totalN (fun m =>
    selWeightInt p d_rate N w m * yInt fullLow u b q k' m idx) (N + 1)

/-- Sum the continuation once for each number of activations. -/
def survivorTotals (fullLow : Uniform2754.Small.Packed.Low) (u b q k' : ℕ)
    (nextT : ℕ → ℕ) : List ℕ :=
  List.ofFn (n := q - k' + 1) fun m =>
    Uniform2754.Small.Packed.totalN
      (fun idx => yInt fullLow u b q k' m.val idx * nextT idx) (q + 1)

/-- Both activation counts use the same choice of w for all survivors. -/
def selectorBill (p d N w : ℕ) (F : List ℕ) : ℕ :=
  Uniform2754.Small.Packed.totalN (fun i =>
    Uniform2754.Small.Packed.totalN (fun j =>
      selPairInt p d N w i j * F.getD (i + j) 0) (N - w + 1)) (w + 1)

def checkRowStep (fullLow : Uniform2754.Small.Packed.Low)
    (u b q : ℕ) (curT nextT : ℕ → ℕ) (k' : ℕ) : Bool :=
  let N := q - k'
  let p := Uniform2754.Small.Packed.num u b
  let d := Uniform2754.Small.Packed.den u b
  let F := survivorTotals fullLow u b q k' nextT
  (List.range (N + 1)).all fun w =>
    natLeBool (selectorBill p d N w F)
      (curT k' * (d ^ N * 111 ^ N * yCommonDen u b q k'))

/-- Backward-step check across all `0 ≤ k' ≤ q` at block `b`. -/
def checkBlockStep (fullLow : Uniform2754.Small.Packed.Low)
    (q u b : ℕ) (curT nextT : ℕ → ℕ) : Bool :=
  (List.range (q + 1)).all (checkRowStep fullLow u b q curT nextT)

/-- Full-degree rounded-radius check against a cell's `rad` table for `b < 11`, `k' ≤ min 8 q`, `m ≤ q - k'`. -/
def checkCellRadii (fullLow : Uniform2754.Small.Packed.Low)
    (q u : ℕ) (valT : ℕ → ℕ → ℕ) (cellRad : ℕ → ℕ → ℕ → ℕ) : Bool :=
  (List.range 11).all fun b =>
    (List.range (min 8 q + 1)).all fun k' =>
      (List.range (q - k' + 1)).all fun m =>
        natLeBool
          (Uniform2754.Small.Packed.rounded
            (fullLow (Uniform2754.Small.Packed.shape u b) k' m)
            (valT (b + 1)) (k' + m) (fullDenom u b k' m))
          (cellRad b k' m)

/-- Complete per-cell scalar continuation certificate: terminal `ChainGuard.seed`, 11 backward
    steps, root `k' ≥ 9` comparison against `scalar0`, and full-degree `rad` comparison. -/
def checkCellScalar (fullLow : Uniform2754.Small.Packed.Low)
    (q u : ℕ) (valT : ℕ → ℕ → ℕ) (scalar0 : ℕ → ℕ) (cellRad : ℕ → ℕ → ℕ → ℕ) : Bool :=
  ((List.range (q + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (q - k')) (valT 11 k')) &&
  ((List.range 11).all fun b =>
      checkBlockStep fullLow q u b (valT b) (valT (b + 1))) &&
  ((List.range (q + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT 0 k') (scalar0 k') else true) &&
  checkCellRadii fullLow q u valT cellRad

open scoped Classical BigOperators
noncomputable section

/-! ### Section 1 Proofs: Base-`2^768` Survivor Extraction from `checkedPlane` -/

theorem denomBound28 (b k m : ℕ) (h : k + m ≤ 28) :
    Reentry.ChainBins.Spill.denom b k m < R768 := by
  have q : Paths.radix b ≤ 2048 := (Paths.limits b).2
  have h16 : 16 * Paths.radix b ≤ 32768 * 2048 := by omega
  have h32 : 32768 * Paths.radix b ≤ 32768 * 2048 := Nat.mul_le_mul_left 32768 q
  unfold Reentry.ChainBins.Spill.denom R768
  calc
    Paths.radix b * (16 * Paths.radix b) ^ k * (32768 * Paths.radix b) ^ m
      ≤ 2048 * (32768 * 2048) ^ k * (32768 * 2048) ^ m :=
        Nat.mul_le_mul
          (Nat.mul_le_mul q (Nat.pow_le_pow_left h16 k))
          (Nat.pow_le_pow_left h32 m)
    _ = 2048 * (32768 * 2048) ^ (k + m) := by rw [mul_assoc, ← pow_add]
    _ ≤ 2048 * (32768 * 2048) ^ 28 :=
        Nat.mul_le_mul_left 2048 (Nat.pow_le_pow_right (by norm_num) h)
    _ < 2 ^ 768 := by norm_num

theorem templateBound28 (s k m i : ℕ) (h : k + m ≤ 28) :
    Reentry.ChainBins.Spill.template s k m i < R768 :=
  (Reentry.ChainBins.Spill.histBound _ _ _ _ _).trans_lt (denomBound28 _ _ _ h)

theorem bounded768_lt {f : ℕ → ℕ} {n : ℕ} (h : bounded768 f n = true)
    {i : ℕ} (hi : i ≤ n) : f i < R768 := by
  unfold bounded768 at h
  have hi' : i ∈ List.range (n + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hi)
  have hle : f i + 1 ≤ R768 := natLeBool_iff.mp (List.all_eq_true.mp h i hi')
  omega

theorem unique768 {f g : ℕ → ℕ} {n : ℕ}
    (hf : ∀ i ≤ n, f i < R768) (hg : bounded768 g n = true)
    (heq : (∑ i ∈ Finset.range (n + 1), (f i : ℤ) * (R768 : ℤ) ^ i) = (lift768 g n : ℤ))
    (i : ℕ) (hi : i ≤ n) : f i = g i := by
  have hR : 0 < R768 := by unfold R768; norm_num
  have hsame : _root_.Alias29.Radix.encode R768 (n + 1) f =
      _root_.Alias29.Radix.encode R768 (n + 1) g := by
    apply Nat.cast_injective (R := ℤ)
    rw [lift768, Uniform2754.Small.Packed.totalNeq] at heq
    unfold _root_.Alias29.Radix.encode
    push_cast [R768] at heq ⊢
    exact heq
  have h := congrArg (fun z => _root_.Alias29.Radix.unpack R768 z i) hsame
  have h1 := _root_.Alias29.Radix.extract R768 hR (n + 1) f
    (fun j hj => hf j (Nat.le_of_lt_succ hj)) i (Nat.lt_succ_of_le hi)
  have h2 := _root_.Alias29.Radix.extract R768 hR (n + 1) g
    (fun j hj => bounded768_lt hg (Nat.le_of_lt_succ hj)) i (Nat.lt_succ_of_le hi)
  exact h1.symm.trans (h.trans h2)

theorem planeSide_eq_side {s : ℕ} (hs : s < 6) :
    planeSide s = Uniform2754.Small.Packed.Dense.side s := by
  unfold planeSide Uniform2754.Small.Packed.Dense.side
    Reentry.ChainBins.Spill.rowBlock Paths.cap
  interval_cases s <;> rfl

/-- Base-`2^768` single-slot signed polynomial value. -/
def value768 (k m code : ℕ) : ℤ :=
  if code = 0 then 0
  else
    Uniform2754.Small.Packed.Dense.signed code *
      polyQuad768 k m
        (Uniform2754.Small.Packed.Profile.part code 0,
         Uniform2754.Small.Packed.Profile.part code 1,
         Uniform2754.Small.Packed.Profile.part code 2,
         Uniform2754.Small.Packed.Profile.part code 3)

/-- Base-`2^768` 4D plane polynomial sum. -/
def evalPlane768 (L k m : ℕ) (p : Uniform2754.Small.Packed.Dense.Plane) : ℤ :=
  Uniform2754.Small.Packed.Dense.isum (fun x =>
    Uniform2754.Small.Packed.Dense.isum (fun y =>
      Uniform2754.Small.Packed.Dense.isum (fun z =>
        Uniform2754.Small.Packed.Dense.isum (fun w =>
          value768 k m (Uniform2754.Small.Packed.Dense.slot (p x y) (z * L + w))) L) L) L) L

theorem correct768 {code a b c d : ℕ} {w : ℤ}
    (ok : Uniform2754.Small.Packed.Dense.agrees code w a b c d = true) (k m : ℕ) :
    value768 k m code =
      w * ((a : ℤ) + (R768 : ℤ) * (b : ℤ)) ^ k *
        ((c : ℤ) + (R768 : ℤ) * (d : ℤ)) ^ m := by
  unfold Uniform2754.Small.Packed.Dense.agrees at ok
  by_cases hw0 : w = 0
  · rw [if_pos hw0, decide_eq_true_eq] at ok
    rw [ok, hw0, value768, if_pos rfl, zero_mul, zero_mul]
  · rw [if_neg hw0, decide_eq_true_eq] at ok
    obtain ⟨ew, ea, eb, ec, ed⟩ := ok
    have hnz : code ≠ 0 := by
      rintro rfl
      exact hw0 (by rw [← ew]; rfl)
    rw [value768, if_neg hnz, ew, ea, eb, ec, ed]
    unfold polyQuad768 polyCenter768 polyEntrant768
    ring

theorem plane_eq768 {s : ℕ} {p : Uniform2754.Small.Packed.Dense.Plane}
    (ok : Reentry.ChainBins.Spill.checkedPlane s p = true) (k m : ℕ) :
    Reentry.ChainBins.Spill.signed
      (Reentry.ChainBins.Spill.rowWidth s) (Reentry.ChainBins.Spill.rowBlock s) k m (R768 : ℤ) =
      evalPlane768 (Uniform2754.Small.Packed.Dense.side s) k m p := by
  rw [Reentry.ChainBins.Spill.signed, Uniform2754.Small.Packed.Dense.grid]
  unfold evalPlane768
  simp only [Uniform2754.Small.Packed.Dense.isum_eq, Uniform2754.Small.Packed.Dense.side]
  refine Finset.sum_congr rfl fun x hx => ?_
  refine Finset.sum_congr rfl fun y hy => ?_
  refine Finset.sum_congr rfl fun z hz => ?_
  refine Finset.sum_congr rfl fun w hw => ?_
  exact (correct768
    (Reentry.ChainBins.Spill.agreePlane ok x y z w
      (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
      (Finset.mem_range.mp hz) (Finset.mem_range.mp hw)) k m).symm

/-- Depth invariant for `IntTree`. -/
def IntTree.wf : ℕ → IntTree → Prop
  | _, .zero => True
  | 0, .leaf _ => True
  | d + 1, .node l r => IntTree.wf d l ∧ IntTree.wf d r
  | _, _ => False

private theorem IntTree.wf_zero (d : ℕ) : IntTree.wf d .zero := by
  cases d <;> trivial

private theorem IntTree.eval_zero (f : ℕ × ℕ × ℕ × ℕ → ℤ) (d : ℕ) (kt : KeyTree) :
    IntTree.eval f d kt .zero = 0 := by
  cases d <;> cases kt <;> rfl

theorem KeyTree.find_lt : ∀ (d : ℕ) (kt : KeyTree) (target : ℕ),
    KeyTree.find d kt target < 2 ^ d
  | 0, _, _ => by
      show 0 < 2 ^ 0
      norm_num
  | d + 1, .leaf _ _ _ _, _ => Nat.two_pow_pos (d + 1)
  | d + 1, .node split l r, target => by
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ']; omega
      show (if natLeBool split target then 2 ^ d + KeyTree.find d r target
        else KeyTree.find d l target) < 2 ^ (d + 1)
      by_cases h : natLeBool split target = true
      · rw [if_pos h]
        have hr := KeyTree.find_lt d r target
        omega
      · rw [if_neg h]
        have hl := KeyTree.find_lt d l target
        omega

theorem IntTree.eval_addAt (f : ℕ × ℕ × ℕ × ℕ → ℤ) :
    ∀ (d : ℕ) (kt : KeyTree) (_ : KeyTree.wf d kt = true)
      (it : IntTree) (_ : IntTree.wf d it)
      (idx : ℕ) (_ : idx < 2 ^ d) (δ : ℤ),
      IntTree.wf d (IntTree.addAt d it idx δ) ∧
        IntTree.eval f d kt (IntTree.addAt d it idx δ) =
          IntTree.eval f d kt it + δ * f (KeyTree.get d kt idx)
  | 0, .leaf a b c d, _, .zero, _, _, _, δ => by
      refine ⟨trivial, ?_⟩
      show δ * f (a, b, c, d) = 0 + δ * f (a, b, c, d)
      ring
  | 0, .leaf a b c d, _, .leaf v, _, _, _, δ => by
      refine ⟨trivial, ?_⟩
      show (v + δ) * f (a, b, c, d) = v * f (a, b, c, d) + δ * f (a, b, c, d)
      ring
  | 0, .leaf _ _ _ _, _, .node _ _, hit, _, _, _ => False.elim hit
  | 0, .node _ _ _, hkt, _, _, _, _, _ => by cases hkt
  | d + 1, .leaf _ _ _ _, hkt, _, _, _, _, _ => by cases hkt
  | d + 1, .node split kl kr, hkt, .zero, _, idx, hidx, δ => by
      obtain ⟨hkl, hkr⟩ := Bool.and_eq_true_iff.mp hkt
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ']; omega
      have hadd_def :
          IntTree.addAt (d + 1) .zero idx δ =
            (if natLeBool (2 ^ d) idx then
              .node .zero (IntTree.addAt d .zero (idx - 2 ^ d) δ)
            else
              .node (IntTree.addAt d .zero idx δ) .zero) := rfl
      have hget_def :
          KeyTree.get (d + 1) (.node split kl kr) idx =
            (if natLeBool (2 ^ d) idx then KeyTree.get d kr (idx - 2 ^ d)
            else KeyTree.get d kl idx) := rfl
      rw [hadd_def, hget_def]
      by_cases hge : natLeBool (2 ^ d) idx = true
      · rw [if_pos hge, if_pos hge]
        have hle : 2 ^ d ≤ idx := natLeBool_iff.mp hge
        have hlt : idx - 2 ^ d < 2 ^ d := by omega
        obtain ⟨hwf, hev⟩ :=
          IntTree.eval_addAt f d kr hkr .zero (IntTree.wf_zero d) (idx - 2 ^ d) hlt δ
        refine ⟨⟨IntTree.wf_zero d, hwf⟩, ?_⟩
        show IntTree.eval f d kl .zero +
            IntTree.eval f d kr (IntTree.addAt d .zero (idx - 2 ^ d) δ) =
          IntTree.eval f (d + 1) (.node split kl kr) .zero +
            δ * f (KeyTree.get d kr (idx - 2 ^ d))
        rw [hev, IntTree.eval_zero f d kl, IntTree.eval_zero f d kr,
          IntTree.eval_zero f (d + 1) (.node split kl kr)]
        ring
      · rw [if_neg hge, if_neg hge]
        have hnot : ¬ (2 ^ d ≤ idx) := fun hle => hge (natLeBool_iff.mpr hle)
        have hlt : idx < 2 ^ d := by omega
        obtain ⟨hwf, hev⟩ :=
          IntTree.eval_addAt f d kl hkl .zero (IntTree.wf_zero d) idx hlt δ
        refine ⟨⟨hwf, IntTree.wf_zero d⟩, ?_⟩
        show IntTree.eval f d kl (IntTree.addAt d .zero idx δ) +
            IntTree.eval f d kr .zero =
          IntTree.eval f (d + 1) (.node split kl kr) .zero +
            δ * f (KeyTree.get d kl idx)
        rw [hev, IntTree.eval_zero f d kl, IntTree.eval_zero f d kr,
          IntTree.eval_zero f (d + 1) (.node split kl kr)]
        ring
  | d + 1, .node split kl kr, hkt, .leaf _, hit, _, _, _ => False.elim hit
  | d + 1, .node split kl kr, hkt, .node tl tr, hit, idx, hidx, δ => by
      obtain ⟨hkl, hkr⟩ := Bool.and_eq_true_iff.mp hkt
      obtain ⟨htl, htr⟩ := hit
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ']; omega
      have hadd_def :
          IntTree.addAt (d + 1) (.node tl tr) idx δ =
            (if natLeBool (2 ^ d) idx then
              .node tl (IntTree.addAt d tr (idx - 2 ^ d) δ)
            else
              .node (IntTree.addAt d tl idx δ) tr) := rfl
      have hget_def :
          KeyTree.get (d + 1) (.node split kl kr) idx =
            (if natLeBool (2 ^ d) idx then KeyTree.get d kr (idx - 2 ^ d)
            else KeyTree.get d kl idx) := rfl
      rw [hadd_def, hget_def]
      by_cases hge : natLeBool (2 ^ d) idx = true
      · rw [if_pos hge, if_pos hge]
        have hle : 2 ^ d ≤ idx := natLeBool_iff.mp hge
        have hlt : idx - 2 ^ d < 2 ^ d := by omega
        obtain ⟨hwf, hev⟩ := IntTree.eval_addAt f d kr hkr tr htr (idx - 2 ^ d) hlt δ
        refine ⟨⟨htl, hwf⟩, ?_⟩
        show IntTree.eval f d kl tl +
            IntTree.eval f d kr (IntTree.addAt d tr (idx - 2 ^ d) δ) =
          (IntTree.eval f d kl tl + IntTree.eval f d kr tr) +
            δ * f (KeyTree.get d kr (idx - 2 ^ d))
        rw [hev]
        ring
      · rw [if_neg hge, if_neg hge]
        have hnot : ¬ (2 ^ d ≤ idx) := fun hle => hge (natLeBool_iff.mpr hle)
        have hlt : idx < 2 ^ d := by omega
        obtain ⟨hwf, hev⟩ := IntTree.eval_addAt f d kl hkl tl htl idx hlt δ
        refine ⟨⟨hwf, htr⟩, ?_⟩
        show IntTree.eval f d kl (IntTree.addAt d tl idx δ) +
            IntTree.eval f d kr tr =
          (IntTree.eval f d kl tl + IntTree.eval f d kr tr) +
            δ * f (KeyTree.get d kl idx)
        rw [hev]
        ring

private theorem quadEqBool_eq {q1 q2 : ℕ × ℕ × ℕ × ℕ} (h : quadEqBool q1 q2 = true) :
    q1 = q2 := by
  rcases q1 with ⟨a1, b1, c1, d1⟩
  rcases q2 with ⟨a2, b2, c2, d2⟩
  change ((a1 == a2) && (b1 == b2) && (c1 == c2) && (d1 == d2)) = true at h
  obtain ⟨h123, h4⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h123
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
  rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2, beq_iff_eq.mp h3, beq_iff_eq.mp h4]

private theorem foldRange_wf {depth : ℕ}
    {step : Bool × IntTree → ℕ → Bool × IntTree}
    (hwf : ∀ st i, IntTree.wf depth st.2 → IntTree.wf depth (step st i).2) :
    ∀ (n : ℕ) (st : Bool × IntTree),
      IntTree.wf depth st.2 → IntTree.wf depth (foldRange step st n).2
  | 0, _, h => h
  | n + 1, st, h => hwf (foldRange step st n) n (foldRange_wf hwf n st h)

private theorem foldRange_eval {depth : ℕ} {kt : KeyTree}
    {step : Bool × IntTree → ℕ → Bool × IntTree}
    {val : ℕ → ℕ → ℕ → ℤ}
    (hwf : ∀ st i, IntTree.wf depth st.2 → IntTree.wf depth (step st i).2)
    (heval : ∀ st i, IntTree.wf depth st.2 → (step st i).1 = true →
      st.1 = true ∧ ∀ k m : ℕ,
        IntTree.eval (polyQuad768 k m) depth kt (step st i).2 =
          IntTree.eval (polyQuad768 k m) depth kt st.2 + val k m i) :
    ∀ (n : ℕ) (st : Bool × IntTree),
      IntTree.wf depth st.2 →
      (foldRange step st n).1 = true →
      st.1 = true ∧ ∀ k m : ℕ,
        IntTree.eval (polyQuad768 k m) depth kt (foldRange step st n).2 =
          IntTree.eval (polyQuad768 k m) depth kt st.2 +
            Uniform2754.Small.Packed.Dense.isum (val k m) n
  | 0, st, _, hok => by
      refine ⟨hok, fun k m => ?_⟩
      show IntTree.eval (polyQuad768 k m) depth kt st.2 =
        IntTree.eval (polyQuad768 k m) depth kt st.2 + 0
      ring
  | n + 1, st, hst_wf, hok => by
      have hmid_wf := foldRange_wf hwf n st hst_wf
      obtain ⟨hmid_ok, hstep_eq⟩ := heval (foldRange step st n) n hmid_wf hok
      obtain ⟨hst_ok, hih_eq⟩ := foldRange_eval hwf heval n st hst_wf hmid_ok
      refine ⟨hst_ok, fun k m => ?_⟩
      show IntTree.eval (polyQuad768 k m) depth kt (step (foldRange step st n) n).2 =
        IntTree.eval (polyQuad768 k m) depth kt st.2 +
          (Uniform2754.Small.Packed.Dense.isum (val k m) n + val k m n)
      rw [hstep_eq k m, hih_eq k m]
      ring

private theorem collapseCode_wf {depth : ℕ} {kt : KeyTree} (hkt : KeyTree.wf depth kt = true)
    (st : Bool × IntTree) (code : ℕ) (hst : IntTree.wf depth st.2) :
    IntTree.wf depth (collapseCode depth kt st code).2 := by
  rcases st with ⟨b_ok, tree⟩
  cases b_ok
  · exact hst
  · show IntTree.wf depth
      (if code == 0 then (true, tree)
       else
         let q :=
           (Uniform2754.Small.Packed.Profile.part code 0,
            Uniform2754.Small.Packed.Profile.part code 1,
            Uniform2754.Small.Packed.Profile.part code 2,
            Uniform2754.Small.Packed.Profile.part code 3)
         let idx := KeyTree.find depth kt (code % 2 ^ 72)
         if quadEqBool (KeyTree.get depth kt idx) q then
           (true, IntTree.addAt depth tree idx (Uniform2754.Small.Packed.Dense.signed code))
         else (false, tree)).2
    by_cases hc0 : (code == 0) = true
    · rw [if_pos hc0]
      exact hst
    · rw [if_neg hc0]
      by_cases hq :
          quadEqBool (KeyTree.get depth kt (KeyTree.find depth kt (code % 2 ^ 72)))
            (Uniform2754.Small.Packed.Profile.part code 0,
             Uniform2754.Small.Packed.Profile.part code 1,
             Uniform2754.Small.Packed.Profile.part code 2,
             Uniform2754.Small.Packed.Profile.part code 3) = true
      · rw [if_pos hq]
        exact (IntTree.eval_addAt (fun _ => 0) depth kt hkt tree hst
          (KeyTree.find depth kt (code % 2 ^ 72))
          (KeyTree.find_lt depth kt (code % 2 ^ 72))
          (Uniform2754.Small.Packed.Dense.signed code)).1
      · rw [if_neg hq]
        exact hst

private theorem collapseCode_eval {depth : ℕ} {kt : KeyTree} (hkt : KeyTree.wf depth kt = true)
    (st : Bool × IntTree) (code : ℕ) (hst : IntTree.wf depth st.2)
    (hok : (collapseCode depth kt st code).1 = true) :
    st.1 = true ∧ ∀ k m : ℕ,
      IntTree.eval (polyQuad768 k m) depth kt (collapseCode depth kt st code).2 =
        IntTree.eval (polyQuad768 k m) depth kt st.2 + value768 k m code := by
  rcases st with ⟨b_ok, tree⟩
  cases b_ok
  · cases hok
  · refine ⟨rfl, fun k m => ?_⟩
    have hok' :
        (if code == 0 then (true, tree)
         else
           let q :=
             (Uniform2754.Small.Packed.Profile.part code 0,
              Uniform2754.Small.Packed.Profile.part code 1,
              Uniform2754.Small.Packed.Profile.part code 2,
              Uniform2754.Small.Packed.Profile.part code 3)
           let idx := KeyTree.find depth kt (code % 2 ^ 72)
           if quadEqBool (KeyTree.get depth kt idx) q then
             (true, IntTree.addAt depth tree idx (Uniform2754.Small.Packed.Dense.signed code))
           else (false, tree)).1 = true := hok
    show IntTree.eval (polyQuad768 k m) depth kt
        (if code == 0 then (true, tree)
         else
           let q :=
             (Uniform2754.Small.Packed.Profile.part code 0,
              Uniform2754.Small.Packed.Profile.part code 1,
              Uniform2754.Small.Packed.Profile.part code 2,
              Uniform2754.Small.Packed.Profile.part code 3)
           let idx := KeyTree.find depth kt (code % 2 ^ 72)
           if quadEqBool (KeyTree.get depth kt idx) q then
             (true, IntTree.addAt depth tree idx (Uniform2754.Small.Packed.Dense.signed code))
           else (false, tree)).2 =
      IntTree.eval (polyQuad768 k m) depth kt tree + value768 k m code
    by_cases hc0 : (code == 0) = true
    · rw [if_pos hc0, value768, if_pos (beq_iff_eq.mp hc0), add_zero]
    · rw [if_neg hc0] at hok' ⊢
      have hne : code ≠ 0 := fun he => hc0 (beq_iff_eq.mpr he)
      by_cases hq :
          quadEqBool (KeyTree.get depth kt (KeyTree.find depth kt (code % 2 ^ 72)))
            (Uniform2754.Small.Packed.Profile.part code 0,
             Uniform2754.Small.Packed.Profile.part code 1,
             Uniform2754.Small.Packed.Profile.part code 2,
             Uniform2754.Small.Packed.Profile.part code 3) = true
      · rw [if_pos hq]
        have hev := (IntTree.eval_addAt (polyQuad768 k m) depth kt hkt tree hst
          (KeyTree.find depth kt (code % 2 ^ 72))
          (KeyTree.find_lt depth kt (code % 2 ^ 72))
          (Uniform2754.Small.Packed.Dense.signed code)).2
        rw [hev, quadEqBool_eq hq, value768, if_neg hne]
      · rw [if_neg hq] at hok'
        cases hok'

theorem collapsePlane_eval {depth : ℕ} {kt : KeyTree} (hkt : KeyTree.wf depth kt = true)
    (L : ℕ) (p : Uniform2754.Small.Packed.Dense.Plane)
    (hok : (collapsePlane depth kt L p).1 = true) :
    IntTree.wf depth (collapsePlane depth kt L p).2 ∧
      ∀ k m : ℕ,
        IntTree.eval (polyQuad768 k m) depth kt (collapsePlane depth kt L p).2 =
          evalPlane768 L k m p := by
  let stepW (x y z : ℕ) (st : Bool × IntTree) (w : ℕ) : Bool × IntTree :=
    collapseCode depth kt st (Uniform2754.Small.Packed.Dense.slot (p x y) (z * L + w))
  let stepZ (x y : ℕ) (st : Bool × IntTree) (z : ℕ) : Bool × IntTree :=
    foldRange (stepW x y z) st L
  let stepY (x : ℕ) (st : Bool × IntTree) (y : ℕ) : Bool × IntTree :=
    foldRange (stepZ x y) st L
  let stepX (st : Bool × IntTree) (x : ℕ) : Bool × IntTree :=
    foldRange (stepY x) st L
  have hwfW : ∀ x y z st w, IntTree.wf depth st.2 → IntTree.wf depth (stepW x y z st w).2 :=
    fun _ _ _ st _ h => collapseCode_wf hkt st _ h
  have hevW : ∀ x y z st w, IntTree.wf depth st.2 → (stepW x y z st w).1 = true →
      st.1 = true ∧ ∀ k m,
        IntTree.eval (polyQuad768 k m) depth kt (stepW x y z st w).2 =
          IntTree.eval (polyQuad768 k m) depth kt st.2 +
            value768 k m (Uniform2754.Small.Packed.Dense.slot (p x y) (z * L + w)) :=
    fun _ _ _ st _ h ho => collapseCode_eval hkt st _ h ho
  have hwfZ : ∀ x y st z, IntTree.wf depth st.2 → IntTree.wf depth (stepZ x y st z).2 :=
    fun x y st z h => foldRange_wf (hwfW x y z) L st h
  have hevZ : ∀ x y st z, IntTree.wf depth st.2 → (stepZ x y st z).1 = true →
      st.1 = true ∧ ∀ k m,
        IntTree.eval (polyQuad768 k m) depth kt (stepZ x y st z).2 =
          IntTree.eval (polyQuad768 k m) depth kt st.2 +
            Uniform2754.Small.Packed.Dense.isum
              (fun w => value768 k m (Uniform2754.Small.Packed.Dense.slot (p x y) (z * L + w))) L :=
    fun x y st z h ho => foldRange_eval (hwfW x y z) (hevW x y z) L st h ho
  have hwfY : ∀ x st y, IntTree.wf depth st.2 → IntTree.wf depth (stepY x st y).2 :=
    fun x st y h => foldRange_wf (hwfZ x y) L st h
  have hevY : ∀ x st y, IntTree.wf depth st.2 → (stepY x st y).1 = true →
      st.1 = true ∧ ∀ k m,
        IntTree.eval (polyQuad768 k m) depth kt (stepY x st y).2 =
          IntTree.eval (polyQuad768 k m) depth kt st.2 +
            Uniform2754.Small.Packed.Dense.isum (fun z =>
              Uniform2754.Small.Packed.Dense.isum (fun w =>
                value768 k m (Uniform2754.Small.Packed.Dense.slot (p x y) (z * L + w))) L) L :=
    fun x st y h ho => foldRange_eval (hwfZ x y) (hevZ x y) L st h ho
  have hwfX : ∀ st x, IntTree.wf depth st.2 → IntTree.wf depth (stepX st x).2 :=
    fun st x h => foldRange_wf (hwfY x) L st h
  have hevX : ∀ st x, IntTree.wf depth st.2 → (stepX st x).1 = true →
      st.1 = true ∧ ∀ k m,
        IntTree.eval (polyQuad768 k m) depth kt (stepX st x).2 =
          IntTree.eval (polyQuad768 k m) depth kt st.2 +
            Uniform2754.Small.Packed.Dense.isum (fun y =>
              Uniform2754.Small.Packed.Dense.isum (fun z =>
                Uniform2754.Small.Packed.Dense.isum (fun w =>
                  value768 k m (Uniform2754.Small.Packed.Dense.slot (p x y) (z * L + w))) L) L) L :=
    fun st x h ho => foldRange_eval (hwfY x) (hevY x) L st h ho
  have hwfAll : IntTree.wf depth (collapsePlane depth kt L p).2 :=
    foldRange_wf hwfX L (true, .zero) (IntTree.wf_zero depth)
  have hevAll := (foldRange_eval hwfX hevX L (true, .zero) (IntTree.wf_zero depth) hok).2
  refine ⟨hwfAll, fun k m => ?_⟩
  have hm := hevAll k m
  change IntTree.eval (polyQuad768 k m) depth kt (collapsePlane depth kt L p).2 =
      IntTree.eval (polyQuad768 k m) depth kt .zero + evalPlane768 L k m p at hm
  rw [IntTree.eval_zero (polyQuad768 k m) depth kt, zero_add] at hm
  exact hm

theorem scaleTreeCenter_eval (k m : ℕ) :
    ∀ (d : ℕ) (kt : KeyTree) (_ : KeyTree.wf d kt = true)
      (it : IntTree) (_ : IntTree.wf d it),
      IntTree.eval (polyEntrant768 m) d kt (scaleTreeCenter k d kt it) =
        IntTree.eval (polyQuad768 k m) d kt it
  | 0, .leaf a b c d, _, .zero, _ => rfl
  | 0, .leaf a b c d, _, .leaf v, _ => by
      show (v * ((a : ℤ) + (R768 : ℤ) * (b : ℤ)) ^ k) * polyEntrant768 m (a, b, c, d) =
        v * polyQuad768 k m (a, b, c, d)
      unfold polyQuad768 polyCenter768
      ring
  | 0, .leaf _ _ _ _, _, .node _ _, hit => False.elim hit
  | 0, .node _ _ _, hkt, _, _ => by cases hkt
  | d + 1, .leaf _ _ _ _, hkt, _, _ => by cases hkt
  | d + 1, .node _ _ _, _, .zero, _ => rfl
  | d + 1, .node _ _ _, _, .leaf _, hit => False.elim hit
  | d + 1, .node split kl kr, hkt, .node tl tr, ⟨htl, htr⟩ => by
      obtain ⟨hkl, hkr⟩ := Bool.and_eq_true_iff.mp hkt
      show IntTree.eval (polyEntrant768 m) d kl (scaleTreeCenter k d kl tl) +
          IntTree.eval (polyEntrant768 m) d kr (scaleTreeCenter k d kr tr) =
        IntTree.eval (polyQuad768 k m) d kl tl + IntTree.eval (polyQuad768 k m) d kr tr
      rw [scaleTreeCenter_eval k m d kl hkl tl htl,
        scaleTreeCenter_eval k m d kr hkr tr htr]

/-- Base-`2^768` survivor extraction theorem: if `checkedPlane s p = true` and
    `checkCollapsedRows768` passes on `collapsePlane depth kt (planeSide s) p`, then
    `Spill.template s k m i = fullLow s k m i` for every `k + m ≤ 28` and `i ≤ k + m`. -/
theorem template_eq_of_collapsedRows768 {s depth : ℕ} (hs : s < 6)
    {p : Uniform2754.Small.Packed.Dense.Plane}
    (hplane : Reentry.ChainBins.Spill.checkedPlane s p = true)
    {kt : KeyTree} {fullLow : Uniform2754.Small.Packed.Low}
    (hrows : checkCollapsedRows768 depth kt
      (collapsePlane depth kt (planeSide s) p) fullLow s = true)
    {k m : ℕ} (hk : k + m ≤ 28) {i : ℕ} (hi : i ≤ k + m) :
    Reentry.ChainBins.Spill.template s k m i = fullLow s k m i := by
  unfold checkCollapsedRows768 at hrows
  obtain ⟨h12, hall⟩ := Bool.and_eq_true_iff.mp hrows
  obtain ⟨hkt, hcol⟩ := Bool.and_eq_true_iff.mp h12
  obtain ⟨hwf, hevPlane⟩ := collapsePlane_eval hkt (planeSide s) p hcol
  have hk_mem : k ∈ List.range 29 := List.mem_range.mpr (by omega)
  have hrow := List.all_eq_true.mp hall k hk_mem
  unfold checkCenterRow768 at hrow
  have hm_mem : m ∈ List.range (29 - k) := List.mem_range.mpr (by omega)
  obtain ⟨hbnd, heq_b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hrow m hm_mem)
  have heq := beq_iff_eq.mp heq_b
  rw [scaleTreeCenter_eval k m depth kt hkt _ hwf, hevPlane k m,
    planeSide_eq_side hs, ← plane_eq768 hplane k m,
    ← Reentry.ChainBins.Spill.histSigned
      (Reentry.ChainBins.Spill.rowWidth s) (Reentry.ChainBins.Spill.rowBlock s) k m (R768 : ℤ)] at heq
  change (∑ j ∈ Finset.range (k + m + 1),
      (Reentry.ChainBins.Spill.template s k m j : ℤ) * (R768 : ℤ) ^ j) =
    (lift768 (fullLow s k m) (k + m) : ℤ) at heq
  exact unique768 (fun j _ => templateBound28 s k m j hk) hbnd heq i hi

/-! ### Section 2 Proofs: Backward Scalar Step and Full-Rank `Spill.Radius` -/

private theorem choose_one_eq : ∀ n : ℕ, n.choose 1 = n
  | 0 => rfl
  | n + 1 => by
      rw [Nat.choose_succ_succ, Nat.choose_zero_right, choose_one_eq n]
      omega

private theorem choose_mul_succ :
    ∀ (n k : ℕ), n.choose k * (n + 1) = (n + 1).choose (k + 1) * (k + 1)
  | 0, 0 => rfl
  | 0, _ + 1 => by simp [Nat.choose]
  | n + 1, 0 => by
      rw [Nat.choose_zero_right, choose_one_eq (n + 2)]
      ring
  | n + 1, k + 1 => by
      have ih1 := choose_mul_succ n k
      have ih2 := choose_mul_succ n (k + 1)
      rw [Nat.choose_succ_succ n k, Nat.choose_succ_succ (n + 1) (k + 1)]
      calc
        (n.choose k + n.choose (k + 1)) * (n + 2)
          = n.choose k * (n + 1) + n.choose (k + 1) * (n + 1) +
              (n.choose k + n.choose (k + 1)) := by ring
        _ = (n + 1).choose (k + 1) * (k + 1) + (n + 1).choose (k + 2) * (k + 2) +
              (n + 1).choose (k + 1) := by
              rw [ih1, ih2, ← Nat.choose_succ_succ n k]
        _ = ((n + 1).choose (k + 1) + (n + 1).choose (k + 2)) * (k + 2) := by ring

theorem fastChoose_eq_choose : ∀ (n k : ℕ), fastChoose n k = n.choose k
  | _, 0 => by rw [fastChoose, Nat.choose_zero_right]
  | 0, _ + 1 => rfl
  | n + 1, k + 1 => by
      rw [fastChoose, fastChoose_eq_choose n k, choose_mul_succ n k,
        Nat.mul_div_cancel _ (Nat.succ_pos k)]

theorem alphabet_pos (s : ℕ) : 0 < Uniform2754.Small.Packed.alphabet s := by
  unfold Uniform2754.Small.Packed.alphabet
  split_ifs <;> norm_num

theorem alphabet_shape_eq_radix (u b : ℕ) :
    Uniform2754.Small.Packed.alphabet (Uniform2754.Small.Packed.shape u b) = Paths.radix b := by
  unfold Uniform2754.Small.Packed.alphabet Uniform2754.Small.Packed.shape
    Uniform2754.Small.Packed.skip Paths.radix
  split_ifs <;> omega

theorem fullDenom_pos (u b k' m : ℕ) : 0 < fullDenom u b k' m := by
  unfold fullDenom
  have hr := alphabet_pos (Uniform2754.Small.Packed.shape u b)
  positivity

theorem fullDenom_eq_denom (u b k' m : ℕ) :
    fullDenom u b k' m = Reentry.ChainBins.Spill.denom b k' m := by
  unfold fullDenom Reentry.ChainBins.Spill.denom
  rw [alphabet_shape_eq_radix]

theorem yCommonDen_pos (u b q k' : ℕ) : 0 < yCommonDen u b q k' := by
  unfold yCommonDen
  have hr := alphabet_pos (Uniform2754.Small.Packed.shape u b)
  positivity

/-- Exact rational radius `∑_{i=0}^{k'+m} Y_b(k', m, i) * (valT (b+1) i / 2^244)`. -/
def exactRad (fullLow : Uniform2754.Small.Packed.Low) (valT : ℕ → ℕ → ℕ)
    (u b k' m : ℕ) : ℚ :=
  Uniform2754.Small.Packed.bill
    (fullLow (Uniform2754.Small.Packed.shape u b) k' m)
    (valT (b + 1)) (k' + m) (fullDenom u b k' m) (2 ^ 244)

/-- Padded rational matrix entry `Y_b(k', m, idx)` (`0` when `idx > k' + m`). -/
def yRat (fullLow : Uniform2754.Small.Packed.Low) (u b k' m idx : ℕ) : ℚ :=
  if idx ≤ k' + m then
    (fullLow (Uniform2754.Small.Packed.shape u b) k' m idx : ℚ) /
      (fullDenom u b k' m : ℚ) * (((111 : ℚ) / 100) ^ 2) ^ (k' + m - idx)
  else 0

private theorem exactRad_eq_sum_q (fullLow : Uniform2754.Small.Packed.Low)
    (valT : ℕ → ℕ → ℕ) (u b q k' m : ℕ) (hm : k' + m ≤ q) :
    exactRad fullLow valT u b k' m =
      ∑ idx ∈ Finset.range (q + 1),
        yRat fullLow u b k' m idx * ((valT (b + 1) idx : ℚ) / (2 ^ 244 : ℚ)) := by
  unfold exactRad Uniform2754.Small.Packed.bill
  have hsub : Finset.range (k' + m + 1) ⊆ Finset.range (q + 1) :=
    Finset.range_mono (by omega)
  have hcongr :
      (∑ idx ∈ Finset.range (k' + m + 1),
        (fullLow (Uniform2754.Small.Packed.shape u b) k' m idx : ℚ) /
          (fullDenom u b k' m : ℚ) *
          ((valT (b + 1) idx : ℚ) / ((2 ^ 244 : ℕ) : ℚ) *
            (((111 : ℚ) / 100) ^ 2) ^ (k' + m - idx))) =
      ∑ idx ∈ Finset.range (k' + m + 1),
        yRat fullLow u b k' m idx * ((valT (b + 1) idx : ℚ) / (2 ^ 244 : ℚ)) := by
    refine Finset.sum_congr rfl fun idx hidx => ?_
    have hle : idx ≤ k' + m := Nat.le_of_lt_succ (Finset.mem_range.mp hidx)
    unfold yRat
    rw [if_pos hle]
    push_cast
    ring
  rw [hcongr]
  refine Finset.sum_subset hsub fun idx _ hnot => ?_
  have hgt : ¬ (idx ≤ k' + m) := fun hle =>
    hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
  unfold yRat
  rw [if_neg hgt, zero_mul]

private theorem yInt_rat_alg {fl rBase r32m r32rem p123 p10pw p10rem : ℚ}
    (hb : rBase ≠ 0) (hm1 : r32m ≠ 0) (hm2 : r32rem ≠ 0)
    (hp1 : p10pw ≠ 0) (hp2 : p10rem ≠ 0) :
    (fl * r32rem * p123 * p10rem) / (rBase * (r32m * r32rem) * (p10pw * p10rem)) =
      (fl / (rBase * r32m)) * (p123 / p10pw) := by
  rw [div_mul_div_comm,
    div_eq_div_iff
      (mul_ne_zero (mul_ne_zero hb (mul_ne_zero hm1 hm2)) (mul_ne_zero hp1 hp2))
      (mul_ne_zero (mul_ne_zero hb hm1) hp1)]
  ring

private theorem yInt_div_eq (fullLow : Uniform2754.Small.Packed.Low)
    {u b q k' m : ℕ} (hk' : k' ≤ q) (hm : m ≤ q - k') (idx : ℕ) :
    (yInt fullLow u b q k' m idx : ℚ) / (yCommonDen u b q k' : ℚ) =
      yRat fullLow u b k' m idx := by
  unfold yInt yRat
  by_cases hidx : idx ≤ k' + m
  · rw [if_pos (natLeBool_iff.mpr hidx), if_pos hidx]
    let r := Uniform2754.Small.Packed.alphabet (Uniform2754.Small.Packed.shape u b)
    have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (alphabet_pos _)
    have hrBase_ne : ((r : ℚ) * (16 * (r : ℚ)) ^ k') ≠ 0 := by positivity
    have hm1_ne : ((32768 * (r : ℚ)) ^ m) ≠ 0 := by positivity
    have hm2_ne : ((32768 * (r : ℚ)) ^ (q - k' - m)) ≠ 0 := by positivity
    have hp1_ne : ((10000 : ℚ) ^ (k' + m - idx)) ≠ 0 := by positivity
    have hp2_ne : ((10000 : ℚ) ^ (q - (k' + m - idx))) ≠ 0 := by positivity
    have hm_add : m + (q - k' - m) = q - k' := by omega
    have hpw_add : (k' + m - idx) + (q - (k' + m - idx)) = q := by omega
    have h111 : (((111 : ℚ) / 100) ^ 2) ^ (k' + m - idx) =
        ((12321 : ℚ) ^ (k' + m - idx)) / ((10000 : ℚ) ^ (k' + m - idx)) := by
      rw [show ((111 : ℚ) / 100) ^ 2 = (12321 : ℚ) / 10000 by norm_num, div_pow]
    rw [h111]
    unfold yCommonDen fullDenom
    push_cast
    rw [show (32768 * (r : ℚ)) ^ (q - k') =
          (32768 * (r : ℚ)) ^ m * (32768 * (r : ℚ)) ^ (q - k' - m) by
          rw [← pow_add, hm_add],
      show (10000 : ℚ) ^ q =
          (10000 : ℚ) ^ (k' + m - idx) * (10000 : ℚ) ^ (q - (k' + m - idx)) by
          rw [← pow_add, hpw_add]]
    exact yInt_rat_alg hrBase_ne hm1_ne hm2_ne hp1_ne hp2_ne
  · rw [if_neg (fun ht => hidx (natLeBool_iff.mp ht)), if_neg hidx, Nat.cast_zero, zero_div]

private theorem selPairInt_eq {p d_rate N w i j : ℕ}
    (hd : 0 < d_rate) (hw : w ≤ N) (hj : j ≤ N - w) :
    (Uniform2754.Small.coeff 4 w i *
      Uniform2754.Small.coeff ((p : ℚ) / (d_rate : ℚ)) (N - w) j) *
      ((d_rate : ℚ) ^ N * (100 : ℚ) ^ w * (111 : ℚ) ^ (N - w)) =
    (selPairInt p d_rate N w i j : ℚ) := by
  have hd_ne : (d_rate : ℚ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hdj_ne : ((d_rate : ℚ) ^ j) ≠ 0 := pow_ne_zero j hd_ne
  have hdN : (d_rate : ℚ) ^ N =
      (d_rate : ℚ) ^ w * ((d_rate : ℚ) ^ j * (d_rate : ℚ) ^ (N - w - j)) := by
    rw [← pow_add, ← pow_add, show w + (j + (N - w - j)) = N by omega]
  unfold selPairInt Uniform2754.Small.coeff
  rw [fastChoose_eq_choose, fastChoose_eq_choose, div_pow, hdN]
  push_cast
  have hcancel : ((p : ℚ) ^ j / (d_rate : ℚ) ^ j) * (d_rate : ℚ) ^ j = (p : ℚ) ^ j :=
    div_mul_cancel₀ _ hdj_ne
  calc
    ((w.choose i : ℚ) * (4 : ℚ) ^ i *
        (((N - w).choose j : ℚ) * ((p : ℚ) ^ j / (d_rate : ℚ) ^ j))) *
        ((d_rate : ℚ) ^ w * ((d_rate : ℚ) ^ j * (d_rate : ℚ) ^ (N - w - j)) *
          (100 : ℚ) ^ w * (111 : ℚ) ^ (N - w))
      = ((d_rate : ℚ) ^ w * (100 : ℚ) ^ w * (111 : ℚ) ^ (N - w)) *
          ((w.choose i : ℚ) * (4 : ℚ) ^ i) *
          (((N - w).choose j : ℚ) *
            (((p : ℚ) ^ j / (d_rate : ℚ) ^ j) * (d_rate : ℚ) ^ j) *
            (d_rate : ℚ) ^ (N - w - j)) := by ring
    _ = ((d_rate : ℚ) ^ w * (100 : ℚ) ^ w * (111 : ℚ) ^ (N - w)) *
          ((w.choose i : ℚ) * (4 : ℚ) ^ i) *
          (((N - w).choose j : ℚ) * (p : ℚ) ^ j * (d_rate : ℚ) ^ (N - w - j)) := by
          rw [hcancel]

private theorem sum_selWeightInt_eq (p d_rate N w : ℕ) (hw : w ≤ N) (g : ℕ → ℚ) :
    (∑ m ∈ Finset.range (N + 1), (selWeightInt p d_rate N w m : ℚ) * g m) =
      ∑ i ∈ Finset.range (w + 1), ∑ j ∈ Finset.range (N - w + 1),
        (selPairInt p d_rate N w i j : ℚ) * g (i + j) := by
  have hterm : ∀ m : ℕ,
      (selWeightInt p d_rate N w m : ℚ) * g m =
        ∑ i ∈ Finset.range (w + 1), ∑ j ∈ Finset.range (N - w + 1),
          (if i + j == m then (selPairInt p d_rate N w i j : ℚ) * g m else 0) := by
    intro m
    unfold selWeightInt
    rw [Uniform2754.Small.Packed.totalNeq, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Uniform2754.Small.Packed.totalNeq, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : (i + j == m) = true
    · rw [if_pos hij, if_pos hij]
    · rw [if_neg hij, if_neg hij, Nat.cast_zero, zero_mul]
  rw [Finset.sum_congr rfl fun m _ => hterm m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi' : i ≤ w := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hj' : j ≤ N - w := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hmem : i + j ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single (i + j)
    (fun m _ hne => if_neg (fun ht => hne (beq_iff_eq.mp ht).symm))
    (fun hna => (hna hmem).elim),
    if_pos (beq_self_eq_true (i + j))]

private theorem le_maxOverW (f : ℕ → ℕ) : ∀ {N w : ℕ}, w ≤ N → f w ≤ maxOverW f N
  | 0, w, hw => by
      have hw0 : w = 0 := by omega
      subst hw0
      exact le_rfl
  | N + 1, w, hw => by
      by_cases h : w = N + 1
      · subst h
        exact le_max_right (maxOverW f N) (f (N + 1))
      · exact (le_maxOverW f (by omega : w ≤ N)).trans (le_max_left (maxOverW f N) (f (N + 1)))

private theorem getD_ofFn_eq {α : Type} {n : ℕ} (f : Fin n → α) (d : α)
    {i : ℕ} (hi : i < n) :
    (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  have hlen : i < (List.ofFn f).length := by
    rw [List.length_ofFn]
    exact hi
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_ofFn]

theorem selected_exactRad_le (fullLow : Uniform2754.Small.Packed.Low)
    (valT : ℕ → ℕ → ℕ) {q u b : ℕ} (hu : Reentry.Width u) (hb : b < 11)
    (hblk : checkBlockStep fullLow q u b (valT b) (valT (b + 1)) = true)
    {k' w : ℕ} (hk' : k' ≤ q) (hw : w ≤ q - k') :
    Uniform2754.Small.selected (Reentry.ChainBins.Group.rFee u b) 4 (q - k') w
      (exactRad fullLow valT u b k') ≤
      ((valT b k' : ℚ) / (2 ^ 244 : ℚ)) * ((111 : ℚ) / 100) ^ w := by
  obtain ⟨hd_pos, hrf⟩ := Uniform2754.Small.Packed.denom_rate hu b hb
  let N := q - k'
  let p := Uniform2754.Small.Packed.num u b
  let d_rate := Uniform2754.Small.Packed.den u b
  have hk_mem : k' ∈ List.range (q + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hk')
  have hrow : checkRowStep fullLow u b q (valT b) (valT (b + 1)) k' = true :=
    List.all_eq_true.mp hblk k' hk_mem
  let F := survivorTotals fullLow u b q k' (valT (b + 1))
  have hw_mem : w ∈ List.range (N + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hw)
  have hbill : selectorBill p d_rate N w F ≤
      valT b k' * (d_rate ^ N * 111 ^ N * yCommonDen u b q k') := by
    unfold checkRowStep at hrow
    exact natLeBool_iff.mp (List.all_eq_true.mp hrow w hw_mem)
  let W_scale : ℚ := (d_rate : ℚ) ^ N * (100 : ℚ) ^ w * (111 : ℚ) ^ (N - w)
  let Y_den : ℚ := (yCommonDen u b q k' : ℚ)
  have hW_pos : 0 < W_scale := by
    have hdq : (0 : ℚ) < (d_rate : ℚ) := Nat.cast_pos.mpr hd_pos
    positivity
  have hY_pos : 0 < Y_den := Nat.cast_pos.mpr (yCommonDen_pos u b q k')
  have hU_pos : (0 : ℚ) < (2 ^ 244 : ℚ) := by norm_num
  have hscale_pos : 0 < W_scale * Y_den * (2 ^ 244 : ℚ) :=
    mul_pos (mul_pos hW_pos hY_pos) hU_pos
  apply le_of_mul_le_mul_right _ hscale_pos
  have hlhs_eq :
      Uniform2754.Small.selected (Reentry.ChainBins.Group.rFee u b) 4 N w
        (exactRad fullLow valT u b k') *
        (W_scale * Y_den * (2 ^ 244 : ℚ)) =
      (selectorBill p d_rate N w F : ℚ) := by
    rw [hrf]
    unfold Uniform2754.Small.selected
    have hex_rw : ∀ i ∈ Finset.range (w + 1), ∀ j ∈ Finset.range (N - w + 1),
        (Uniform2754.Small.coeff 4 w i *
          Uniform2754.Small.coeff ((p : ℚ) / (d_rate : ℚ)) (N - w) j *
          exactRad fullLow valT u b k' (i + j)) *
          (W_scale * Y_den * (2 ^ 244 : ℚ)) =
        (selPairInt p d_rate N w i j : ℚ) *
          ∑ idx ∈ Finset.range (q + 1),
            (yInt fullLow u b q k' (i + j) idx : ℚ) * (valT (b + 1) idx : ℚ) := by
      intro i hi j hj
      have hi' : i ≤ w := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hj' : j ≤ N - w := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hij_le : i + j ≤ N := by omega
      have hkm_le : k' + (i + j) ≤ q := by omega
      have hex_eq :
          exactRad fullLow valT u b k' (i + j) =
            ∑ idx ∈ Finset.range (q + 1),
              ((yInt fullLow u b q k' (i + j) idx : ℚ) / Y_den) *
                ((valT (b + 1) idx : ℚ) / (2 ^ 244 : ℚ)) := by
        rw [exactRad_eq_sum_q fullLow valT u b q k' (i + j) hkm_le]
        exact Finset.sum_congr rfl fun idx _ => by
          rw [← yInt_div_eq fullLow hk' hij_le idx]
      rw [hex_eq,
        show (Uniform2754.Small.coeff 4 w i *
            Uniform2754.Small.coeff ((p : ℚ) / (d_rate : ℚ)) (N - w) j *
            ∑ idx ∈ Finset.range (q + 1),
              ((yInt fullLow u b q k' (i + j) idx : ℚ) / Y_den) *
                ((valT (b + 1) idx : ℚ) / (2 ^ 244 : ℚ))) *
            (W_scale * Y_den * (2 ^ 244 : ℚ)) =
          ((Uniform2754.Small.coeff 4 w i *
            Uniform2754.Small.coeff ((p : ℚ) / (d_rate : ℚ)) (N - w) j) * W_scale) *
          ((∑ idx ∈ Finset.range (q + 1),
              ((yInt fullLow u b q k' (i + j) idx : ℚ) / Y_den) *
                ((valT (b + 1) idx : ℚ) / (2 ^ 244 : ℚ))) * (Y_den * (2 ^ 244 : ℚ))) by ring,
        selPairInt_eq hd_pos hw hj']
      refine congrArg ((selPairInt p d_rate N w i j : ℚ) * ·) ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [div_mul_div_comm, div_mul_cancel₀ _ (mul_ne_zero hY_pos.ne' hU_pos.ne')]
    rw [Finset.sum_mul]
    have hsum1 :
        (∑ i ∈ Finset.range (w + 1),
          (∑ j ∈ Finset.range (N - w + 1),
            Uniform2754.Small.coeff 4 w i *
              Uniform2754.Small.coeff ((p : ℚ) / (d_rate : ℚ)) (N - w) j *
              exactRad fullLow valT u b k' (i + j)) *
            (W_scale * Y_den * (2 ^ 244 : ℚ))) =
        ∑ i ∈ Finset.range (w + 1), ∑ j ∈ Finset.range (N - w + 1),
          (selPairInt p d_rate N w i j : ℚ) *
            ∑ idx ∈ Finset.range (q + 1),
              (yInt fullLow u b q k' (i + j) idx : ℚ) * (valT (b + 1) idx : ℚ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj => hex_rw i hi j hj
    rw [hsum1]
    simp only [selectorBill, Uniform2754.Small.Packed.totalNeq, Nat.cast_sum, Nat.cast_mul]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hij : i + j < q - k' + 1 := by omega
    dsimp only [F, survivorTotals]
    rw [getD_ofFn_eq _ _ hij, Uniform2754.Small.Packed.totalNeq]
    simp only [Nat.cast_sum, Nat.cast_mul]
  have hrhs_eq :
      (((valT b k' : ℚ) / (2 ^ 244 : ℚ)) * ((111 : ℚ) / 100) ^ w) *
        (W_scale * Y_den * (2 ^ 244 : ℚ)) =
      ((valT b k' * (d_rate ^ N * 111 ^ N * yCommonDen u b q k') : ℕ) : ℚ) := by
    change (((valT b k' : ℚ) / (2 ^ 244 : ℚ)) * ((111 : ℚ) / 100) ^ w) *
        (((d_rate : ℚ) ^ N * (100 : ℚ) ^ w * (111 : ℚ) ^ (N - w)) *
          (yCommonDen u b q k' : ℚ) * (2 ^ 244 : ℚ)) = _
    rw [div_pow]
    have h100_ne : ((100 : ℚ) ^ w) ≠ 0 := by positivity
    have h111_add : (111 : ℚ) ^ w * (111 : ℚ) ^ (N - w) = (111 : ℚ) ^ N := by
      rw [← pow_add, show w + (N - w) = N by omega]
    push_cast
    calc
      ((valT b k' : ℚ) / (2 : ℚ) ^ 244 * ((111 : ℚ) ^ w / (100 : ℚ) ^ w)) *
          ((d_rate : ℚ) ^ N * (100 : ℚ) ^ w * (111 : ℚ) ^ (N - w) *
            (yCommonDen u b q k' : ℚ) * (2 : ℚ) ^ 244)
        = (((valT b k' : ℚ) / (2 : ℚ) ^ 244) * (2 : ℚ) ^ 244) *
            (((111 : ℚ) ^ w / (100 : ℚ) ^ w) * (100 : ℚ) ^ w) *
            (111 : ℚ) ^ (N - w) * (d_rate : ℚ) ^ N * (yCommonDen u b q k' : ℚ) := by ring
      _ = (valT b k' : ℚ) * ((111 : ℚ) ^ w * (111 : ℚ) ^ (N - w)) *
            (d_rate : ℚ) ^ N * (yCommonDen u b q k' : ℚ) := by
            rw [div_mul_cancel₀ _ hU_pos.ne', div_mul_cancel₀ _ h100_ne]
            ring
      _ = (valT b k' : ℚ) * ((d_rate : ℚ) ^ N * (111 : ℚ) ^ N *
            (yCommonDen u b q k' : ℚ)) := by
            rw [h111_add]; ring
  rw [hlhs_eq, hrhs_eq]
  exact_mod_cast hbill

/-- Full-rank `Spill.Radius` (`cut = 28`) against `exactRad`: holds for every `s : Fin q → Kind`
    at `q ≤ 28`, with no `k + m ≤ 8` cutoff. -/
theorem exactRadius_of_fullLow {fullLow : Uniform2754.Small.Packed.Low}
    (hlow : ∀ s < 6, ∀ k' m, k' + m ≤ 28 → ∀ i ≤ k' + m,
      Reentry.ChainBins.Spill.template s k' m i ≤ fullLow s k' m i)
    {q : ℕ} (hq28 : q ≤ 28) (valT : ℕ → ℕ → ℕ) (u b : ℕ)
    (s : Fin q → Reentry.Paired.ChainHistory.Kind) :
    Reentry.ChainBins.Spill.Radius u b s (111 / 100)
      (fun i => (valT (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (exactRad fullLow valT u b (Uniform2754.Small.size s .center)) 28 := by
  intro A W L ha hw hl
  let k' := Reentry.Paired.ChainHistory.population s .center
  let m := A.card + W.card + L.card
  have hbal := Uniform2754.Small.sizes s
  rw [Fintype.card_fin] at hbal
  have ha_le : A.card ≤ Uniform2754.Small.size s .free := Finset.card_le_card ha
  have hw_le : W.card ≤ Uniform2754.Small.size s .older := Finset.card_le_card hw
  have hl_le : L.card ≤ Uniform2754.Small.size s .fresh := Finset.card_le_card hl
  have hk_eq : Uniform2754.Small.size s .center = k' := rfl
  have hkm28 : k' + m ≤ 28 := by omega
  have hdec : decide (k' + m ≤ 28) = true := decide_eq_true hkm28
  change Reentry.ChainBins.Spill.scalarBill u b s A W L (111 / 100)
      (fun i => (valT (b + 1) i : ℚ) / (2 ^ 244 : ℚ)) (decide (k' + m ≤ 28)) ≤
    exactRad fullLow valT u b k' m
  rw [hdec, Reentry.ChainBins.Spill.low ha hw hl u b (111 / 100)
    (fun i => (valT (b + 1) i : ℚ) / (2 ^ 244 : ℚ))]
  unfold exactRad Uniform2754.Small.Packed.bill
  rw [fullDenom_eq_denom]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi_le : i ≤ k' + m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hsh : Uniform2754.Small.Packed.shape u b < 6 := by
    unfold Uniform2754.Small.Packed.shape Uniform2754.Small.Packed.skip
    split_ifs <;> omega
  have hhist_le :
      Reentry.ChainBins.Spill.hist u b k' m i ≤
        fullLow (Uniform2754.Small.Packed.shape u b) k' m i := by
    rw [Reentry.ChainBins.Spill.shapeEq]
    exact hlow _ hsh k' m hkm28 i hi_le
  have hden_pos : (0 : ℚ) ≤ (Reentry.ChainBins.Spill.denom b k' m : ℚ) :=
    Nat.cast_nonneg _
  have hsurv_nn :
      0 ≤ Reentry.ChainBins.Spill.survivalCost (111 / 100)
        (fun idx => (valT (b + 1) idx : ℚ) / (2 ^ 244 : ℚ)) k' m i := by
    unfold Reentry.ChainBins.Spill.survivalCost
    positivity
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hhist_le) hden_pos) hsurv_nn).trans
    (le_of_eq ?_)
  unfold Reentry.ChainBins.Spill.survivalCost
  push_cast
  rfl

/-- Full-degree `Spill.Radius` (`cut = 28`) against a cell's rounded `rad` table when
    `Small.size s .center ≤ 8` (for the first-discard payment `J_j`). -/
theorem fullRadius_of_cellScalar {fullLow : Uniform2754.Small.Packed.Low}
    (hlow : ∀ s < 6, ∀ k' m, k' + m ≤ 28 → ∀ i ≤ k' + m,
      Reentry.ChainBins.Spill.template s k' m i ≤ fullLow s k' m i)
    {q u : ℕ} (hq28 : q ≤ 28)
    {valT : ℕ → ℕ → ℕ} {scalar0 : ℕ → ℕ} {cellRad : ℕ → ℕ → ℕ → ℕ}
    (hcell : checkCellScalar fullLow q u valT scalar0 cellRad = true)
    {b : ℕ} (hb : b < 11)
    (s : Fin q → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius u b s (111 / 100)
      (fun i => (valT (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (cellRad b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 := by
  unfold checkCellScalar at hcell
  obtain ⟨_, hrad⟩ := Bool.and_eq_true_iff.mp hcell
  unfold checkCellRadii at hrad
  intro A W L ha hw hl
  have hex := exactRadius_of_fullLow hlow hq28 valT u b s A W L ha hw hl
  refine hex.trans ?_
  let k' := Uniform2754.Small.size s .center
  let m := A.card + W.card + L.card
  have hbal := Uniform2754.Small.sizes s
  rw [Fintype.card_fin] at hbal
  have ha_le : A.card ≤ Uniform2754.Small.size s .free := Finset.card_le_card ha
  have hw_le : W.card ≤ Uniform2754.Small.size s .older := Finset.card_le_card hw
  have hl_le : L.card ≤ Uniform2754.Small.size s .fresh := Finset.card_le_card hl
  have hk_min : k' ≤ min 8 q := le_min hk8 (by omega)
  have hm_le : m ≤ q - k' := by omega
  have hr_b := List.all_eq_true.mp hrad b (List.mem_range.mpr hb)
  have hr_k := List.all_eq_true.mp hr_b k' (List.mem_range.mpr (Nat.lt_succ_of_le hk_min))
  have hr_m := natLeBool_iff.mp
    (List.all_eq_true.mp hr_k m (List.mem_range.mpr (Nat.lt_succ_of_le hm_le)))
  have hdot := Uniform2754.Small.Packed.dot_bound
    (fullLow (Uniform2754.Small.Packed.shape u b) k' m)
    (valT (b + 1)) (k' + m) (fullDenom u b k' m) (2 ^ 244)
    (fullDenom_pos u b k' m) (by norm_num)
  unfold exactRad
  refine hdot.trans ?_
  push_cast
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hr_m) (by norm_num)

/-! ### Section 3 Proofs: `ChainBins.Receipt` Assembly and `ScalarRootBound` -/

/-- Assemble `ChainBins.Receipt (H := Fin q) u` from `checkCellScalar = true`. -/
theorem receipt_of_cellScalar {fullLow : Uniform2754.Small.Packed.Low}
    (hlow : ∀ s < 6, ∀ k' m, k' + m ≤ 28 → ∀ i ≤ k' + m,
      Reentry.ChainBins.Spill.template s k' m i ≤ fullLow s k' m i)
    {q u : ℕ} (hu : Reentry.Width u) (hq28 : q ≤ 28)
    {valT : ℕ → ℕ → ℕ} {scalar0 : ℕ → ℕ} {cellRad : ℕ → ℕ → ℕ → ℕ}
    (hcell : checkCellScalar fullLow q u valT scalar0 cellRad = true) :
    Reentry.ChainBins.Receipt (H := Fin q) u
      (fun b => Uniform2754.Small.scalarTable (111 / 100)
        (fun i => (valT b i : ℚ) / (2 ^ 244 : ℚ))) := by
  unfold checkCellScalar at hcell
  obtain ⟨h123, _⟩ := Bool.and_eq_true_iff.mp hcell
  obtain ⟨h12, _⟩ := Bool.and_eq_true_iff.mp h123
  obtain ⟨hseed, hsteps⟩ := Bool.and_eq_true_iff.mp h12
  let T (b i : ℕ) : ℚ := (valT b i : ℚ) / (2 ^ 244 : ℚ)
  have hq_card : Fintype.card (Fin q) = q := Fintype.card_fin q
  have hdata : Uniform2754.Small.ScalarData (Fintype.card (Fin q)) u (111 / 100)
      T (exactRad fullLow valT u) := by
    rw [hq_card]
    refine
      { hd := by norm_num
        rate := fun b hb => by
          rw [(Uniform2754.Small.Packed.denom_rate hu b hb).2]
          positivity
        pos := fun b _ k' _ => div_nonneg (Nat.cast_nonneg _) (by norm_num)
        nz := fun b _ k' _ m => by
          unfold exactRad Uniform2754.Small.Packed.bill
          exact Finset.sum_nonneg fun _ _ => by positivity
        price := fun b hb k' hk' w hw =>
          selected_exactRad_le fullLow valT hu hb
            (List.all_eq_true.mp hsteps b (List.mem_range.mpr hb)) hk' hw }
  refine Uniform2754.Small.scalar_receipt hdata ?_ ?_
  · intro b hb s _ i _
    exact Reentry.ChainBins.Spill.cover (by norm_num)
      (fun j _ => div_nonneg (Nat.cast_nonneg _) (by norm_num))
      (fun _ _ => le_rfl)
      (exactRadius_of_fullLow hlow hq28 valT u b s) i
  · intro g
    have hq_le : Fintype.card (Fin q) ≤ 28 := by rw [hq_card]; exact hq28
    have hupper : ∀ k' ≤ Fintype.card (Fin q),
        Uniform2754.ChainGuard.terminal (Fintype.card (Fin q)) k' ≤ T 11 k' := by
      intro k' hk'
      rw [hq_card] at hk' ⊢
      have hs_le : Uniform2754.ChainGuard.seed k' (q - k') ≤ valT 11 k' :=
        natLeBool_iff.mp
          (List.all_eq_true.mp hseed k' (List.mem_range.mpr (Nat.lt_succ_of_le hk')))
      unfold Uniform2754.ChainGuard.terminal Uniform2754.ChainGuard.U
      change (Uniform2754.ChainGuard.seed k' (q - k') : ℚ) / ((2 ^ 244 : ℕ) : ℚ) ≤
        (valT 11 k' : ℚ) / (2 ^ 244 : ℚ)
      push_cast
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hs_le) (by norm_num)
    have hlast := Uniform2754.ChainGuard.scalarLast (T := T) hq_le hupper g
    unfold Uniform2754.ChainGuard.d at hlast
    exact hlast

private theorem value_zero_zero_eq_linearScore (k : Fin 3) {q : ℕ}
    (a : Fin q → Reentry.Core k) (v : Word44) :
    Reentry.value (Reentry.routeOf k) v
      (Reentry.unitTerms (Reentry.routeOf k) v Reentry.unitScale Reentry.scalePos.le) a 0 0 =
    Reentry.avg (fun ys : Reentry.Strip (Fin q) =>
      suffixMass k a v 0 ys *
        (Reentry.guardLaw (Fin q)).ev
          ((Reentry.guardData (Reentry.routeOf k ∘ a)).g v)) := by
  let p := Reentry.routeOf k ∘ a
  have hm_eq : (Reentry.guardData p).m v =
      (Reentry.guardLaw (Fin q)).ev ((Reentry.guardData p).g v) := by
    rw [Reentry.guardMean]
    exact congrArg Reentry.avg (funext fun c =>
      pow_one (PhysicalRanks.fraction ((Contacts.fromRoute v).site 44)
        (Reentry.couple ((fun j => (p j).site 44), c))))
  unfold Reentry.value Reentry.balance
  refine congrArg Reentry.avg (funext fun ys => ?_)
  unfold Reentry.score Reentry.unitTerms Reentry.terms suffixMass Lanes.pay
  change (if (if Reentry.fullFrom p (Contacts.fromRoute v) 0 then 0 else 0) = 0 then
      (Reentry.guardData p).m v * (1 * Lanes.mass (Reentry.future p v 0 ys))
    else _) =
    Lanes.mass (Reentry.future p v 0 ys) *
      (Reentry.guardLaw (Fin q)).ev ((Reentry.guardData p).g v)
  rw [ite_self, if_pos rfl, hm_eq, one_mul, mul_comm]

private theorem piFinset_rootSet_eq_coreSetFiber (k : Fin 3) (q : ℕ)
    (z : Reentry.Core k) (K : Finset (Fin q)) :
    Fintype.piFinset
      (Reentry.rootSet (Reentry.routeOf k)
        (Contacts.fromRoute (Reentry.coreWord k z)) K) =
    coreSetFiber k q z.1 K := by
  have hA := Reentry.canonical k
  ext a
  simp only [Fintype.mem_piFinset, Reentry.rootSet, coreSetFiber,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.ext_iff]
  refine forall_congr' fun h => ?_
  have hsite_iff :
      (Reentry.routeOf k (a h)).site 0 =
        (Contacts.fromRoute (Reentry.coreWord k z)).site 0 ↔ (a h).1 = z.1 := by
    have h1 : ((Reentry.routeOf k (a h)).site 0).val = (a h).1.val := hA.1 (a h)
    have h2 : ((Contacts.fromRoute (Reentry.coreWord k z)).site 0).val = z.1.val := hA.1 z
    exact ⟨fun e => Fin.ext (h1.symm.trans ((congrArg Fin.val e).trans h2)),
      fun e => Fin.ext (h1.trans ((congrArg Fin.val e).trans h2.symm))⟩
  rw [hsite_iff]

private theorem prod_rootMass_eq_card_coreSetFiber (k : Fin 3) (q : ℕ)
    (z : Reentry.Core k) (K : Finset (Fin q)) :
    (∏ h : Fin q, Reentry.rootMass (Event.width k) K h) =
      ((coreSetFiber k q z.1 K).card : ℚ) := by
  rw [Reentry.exactRoot, Fintype.card_fin, coreSetFiber_card_eq, pow_mul]
  push_cast
  exact mul_comm _ _

private theorem scalarTable_rootGroup_eq {q : ℕ} (T0 : ℕ → ℚ) (K : Finset (Fin q)) :
    Uniform2754.Small.scalarTable (111 / 100) T0
      (fun h : Fin q => Reentry.Paired.ChainHistory.kind 0 (Reentry.Paired.rootGroup K h)) 0 =
    T0 K.card := by
  let s (h : Fin q) : Reentry.Paired.ChainHistory.Kind :=
    Reentry.Paired.ChainHistory.kind 0 (Reentry.Paired.rootGroup K h)
  have hc : Uniform2754.Small.size s .center = K.card := by
    unfold Uniform2754.Small.size Reentry.ChainBins.Group.pool
    refine congrArg Finset.card ?_
    ext h
    rw [Finset.mem_filter]
    change (h ∈ Finset.univ ∧
        Reentry.Paired.ChainHistory.kind 0
          (if h ∈ K then Reentry.Paired.Status.centered else .pending) = .center) ↔
      h ∈ K
    by_cases hh : h ∈ K
    · rw [if_pos hh]
      exact ⟨fun _ => hh, fun _ => ⟨Finset.mem_univ h, rfl⟩⟩
    · rw [if_neg hh]
      refine ⟨fun hp => ?_, fun hk => (hh hk).elim⟩
      have he : Reentry.Paired.ChainHistory.Kind.free = .center := hp.2
      cases he
  have hz : ∀ c : Reentry.Paired.ChainHistory.Kind,
      c ≠ .center → c ≠ .free → Uniform2754.Small.size s c = 0 := by
    intro c hne1 hne2
    unfold Uniform2754.Small.size Reentry.ChainBins.Group.pool
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro h _
    change Reentry.Paired.ChainHistory.kind 0
        (if h ∈ K then Reentry.Paired.Status.centered else .pending) ≠ c
    by_cases hh : h ∈ K
    · rw [if_pos hh]
      exact Ne.symm hne1
    · rw [if_neg hh]
      exact Ne.symm hne2
  have h1 : Uniform2754.Small.size s .one = 0 :=
    hz .one (fun e => by cases e) (fun e => by cases e)
  have h2 : Uniform2754.Small.size s .two = 0 :=
    hz .two (fun e => by cases e) (fun e => by cases e)
  have hfr : Uniform2754.Small.size s .fresh = 0 :=
    hz .fresh (fun e => by cases e) (fun e => by cases e)
  have hol : Uniform2754.Small.size s .older = 0 :=
    hz .older (fun e => by cases e) (fun e => by cases e)
  unfold Uniform2754.Small.scalarTable Uniform2754.Small.factor
  change T0 (Uniform2754.Small.size s .center) *
      (((111 / 100 : ℚ) ^ 2) ^
        (Uniform2754.Small.size s .one + Uniform2754.Small.size s .two +
          Uniform2754.Small.size s .fresh) *
        (111 / 100 : ℚ) ^ Uniform2754.Small.size s .older) = T0 K.card
  rw [hc, h1, h2, hfr, hol]
  ring

/-- Master `ScalarRootBound` theorem: any Product cell `(k, q)` (`k ∈ {0, 1}`, `q ≤ 28`) passing
    `checkCellScalar fullLow q (Event.width k) valT scalar0 cellRad = true` against a certified
    full-rank survivor table `fullLow` satisfies `CellCommon.ScalarRootBound`. -/
theorem scalarRootBound_of_cellScalar {k : Fin 3} (hk : k.val = 0 ∨ k.val = 1)
    {q : ℕ} (hq28 : q ≤ 28) (V : ChainDetailed.Page)
    {fullLow : Uniform2754.Small.Packed.Low}
    (hlow : ∀ s < 6, ∀ k' m, k' + m ≤ 28 → ∀ i ≤ k' + m,
      Reentry.ChainBins.Spill.template s k' m i ≤ fullLow s k' m i)
    {valT : ℕ → ℕ → ℕ} {scalar0 : ℕ → ℕ} {cellRad : ℕ → ℕ → ℕ → ℕ}
    (hcell : checkCellScalar fullLow q (Event.width k) valT scalar0 cellRad = true) :
    CellCommon.ScalarRootBound k
      (fun j : Fin q => nuLawProd k q (j.val + 1))
      (fun _ => Reentry.ZProd k q)
      (CellCommon.LRootGe9 (Event.width k) q V scalar0) := by
  have hu : Reentry.Width (Event.width k) := Reentry.widthOK k
  have hrec := receipt_of_cellScalar hlow hu hq28 hcell
  unfold checkCellScalar at hcell
  obtain ⟨h123, _⟩ := Bool.and_eq_true_iff.mp hcell
  obtain ⟨_, hroot9⟩ := Bool.and_eq_true_iff.mp h123
  refine scalarRootBound_of_linearBound hk V scalar0 ?_
  intro j hj8 z K hK
  have auth := Reentry.canonical k
  have hw_eq : ((Contacts.fromRoute (Reentry.coreWord k z)).site 0).val = z.1.val := auth.1 z
  have hw : ((Contacts.fromRoute (Reentry.coreWord k z)).site 0).val < Event.width k := by
    rw [hw_eq]
    exact z.1.isLt
  have qGood : Reentry.ChainBins.Good (H := Fin q) (Reentry.routeOf k) Prod.fst
      (Reentry.coreWord k z)
      (Reentry.unitTerms (Reentry.routeOf k) (Reentry.coreWord k z)
        Reentry.unitScale Reentry.scalePos.le) 0
      (Uniform2754.Small.scalarTable (H := Fin q) (111 / 100)
        (fun i => (valT 0 i : ℚ) / (2 ^ 244 : ℚ))) :=
    Reentry.ChainBins.allBlocks hu hw
      (fun x => by rw [auth.1 x]; exact x.1.isLt)
      hrec.nz
      (fun b hb => Reentry.ChainBins.validStep hu (Reentry.routeOf k) Prod.fst
        (Reentry.coreWord k z) (hrec.nz _ hb) (hrec.step b hb))
      (Reentry.ChainBins.lastGood (Reentry.routeOf k) Prod.fst (Reentry.coreWord k z)
        hu hw Reentry.scalePos
        (Reentry.ChainBins.tight (Reentry.routeOf k) Prod.fst (Reentry.coreWord k z)
          hu hw hrec.last))
      0 (by norm_num)
  have hbound := qGood
    (Reentry.rootSet (Reentry.routeOf k) (Contacts.fromRoute (Reentry.coreWord k z)) K)
    (Reentry.rootMass (Event.width k) K)
    (Reentry.Paired.rootHistory (Reentry.routeOf k) Prod.fst
      (Contacts.fromRoute (Reentry.coreWord k z)) hu auth K)
    (fun h => by unfold Reentry.Paired.rootGroup; split_ifs <;> trivial)
    0 (by norm_num)
  rw [piFinset_rootSet_eq_coreSetFiber,
    Finset.sum_congr rfl (fun a _ => value_zero_zero_eq_linearScore k a (Reentry.coreWord k z)),
    prod_rootMass_eq_card_coreSetFiber k q z K,
    scalarTable_rootGroup_eq] at hbound
  refine hbound.trans ?_
  have hk9 : 9 ≤ K.card := by omega
  have hK_le_q : K.card ≤ q := by have := j.isLt; omega
  have hr_k := List.all_eq_true.mp hroot9 K.card
    (List.mem_range.mpr (Nat.lt_succ_of_le hK_le_q))
  rw [if_pos (natLeBool_iff.mpr hk9)] at hr_k
  have hv_le : valT 0 (j.val + 1) ≤ scalar0 (j.val + 1) := by
    rw [← hK]
    exact natLeBool_iff.mp hr_k
  rw [hK]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hv_le) (by norm_num)

#print axioms template_eq_of_collapsedRows768
#print axioms selected_exactRad_le
#print axioms fullRadius_of_cellScalar
#print axioms receipt_of_cellScalar
#print axioms scalarRootBound_of_cellScalar
end
end Uniform2754.ChainDetailed.Product
